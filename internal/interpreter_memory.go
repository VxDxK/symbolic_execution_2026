package internal

import (
	"fmt"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
	"symbolic-execution-course/internal/memory"
	"symbolic-execution-course/internal/symbolic"
)

const maxSliceLength = 32

func (i *Interpreter) bind(value ssa.Value, result expr) {
	i.frame().LocalMemory[valueKey(value)] = i.fold(result)
	i.frame().InstructionIndex++
}

func (i *Interpreter) guarded(condition expr, message string, success func(*Interpreter)) []Interpreter {
	condition = i.fold(condition)
	if literal, ok := condition.(*symbolic.BoolConstant); ok {
		if literal.Value {
			success(i)
		} else {
			i.Status, i.Diagnostic = Panicked, message
		}
		return []Interpreter{*i}
	}
	failed := i.clone()
	var states []Interpreter
	if failed.restrict(negate(condition)) {
		failed.Status, failed.Diagnostic = Panicked, message
		states = append(states, failed)
	}
	if i.restrict(condition) {
		success(i)
		states = append(states, *i)
	}
	return states
}

func (i *Interpreter) resolveRuntime(value ssa.Value) *runtimeValue {
	return i.resolveExpression(value).(*runtimeValue)
}

func (i *Interpreter) allocate() address { return address{i.cells.AllocateObject(), intValue(0)} }

func (i *Interpreter) load(loc address, typ types.Type) expr {
	return readValue(i.cells, loc, typ, i.fold)
}

func (i *Interpreter) interpretMemory(element ssa.Instruction) ([]Interpreter, bool) {
	switch inst := element.(type) {
	case *ssa.Alloc:
		i.bind(inst, &runtimeValue{location: i.allocate()})
	case *ssa.Store:
		loc := i.resolveRuntime(inst.Addr).location
		return i.guarded(nonnil(loc), "nil pointer dereference", func(next *Interpreter) {
			next.store(loc, inst.Addr.Type().Underlying().(*types.Pointer).Elem(), next.resolveExpression(inst.Val))
			next.frame().InstructionIndex++
		}), true
	case *ssa.UnOp:
		if inst.Op != token.MUL {
			return nil, false
		}
		loc := i.resolveRuntime(inst.X).location
		return i.guarded(nonnil(loc), "nil pointer dereference", func(next *Interpreter) {
			next.bind(inst, next.load(loc, inst.Type()))
		}), true
	case *ssa.FieldAddr:
		loc := i.resolveRuntime(inst.X).location
		t := inst.X.Type().Underlying().(*types.Pointer).Elem().Underlying().(*types.Struct)
		var offset int64
		for field := 0; field < inst.Field; field++ {
			offset += width(t.Field(field).Type())
		}
		return i.guarded(nonnil(loc), "nil pointer dereference", func(next *Interpreter) {
			next.bind(inst, &runtimeValue{location: loc.plus(intValue(offset))})
		}), true
	case *ssa.Field:
		i.bind(inst, i.resolveRuntime(inst.X).elements[inst.Field])
	case *ssa.IndexAddr:
		base, elem := i.sequence(inst.X)
		index := i.index(inst.Index)
		return i.guarded(both(nonnil(base.location), indexInBounds(index, base.length)), "index out of range or nil array pointer", func(next *Interpreter) {
			next.bind(inst, &runtimeValue{location: base.location.element(index, elem)})
		}), true
	case *ssa.Index:
		base := i.resolveRuntime(inst.X)
		index := i.index(inst.Index)
		if base.elements != nil {
			return i.guarded(indexInBounds(index, intValue(int64(len(base.elements)))), "index out of range", func(next *Interpreter) {
				loc := next.allocate()
				next.store(loc, inst.X.Type(), base)
				next.bind(inst, next.load(loc.element(index, inst.Type()), inst.Type()))
			}), true
		}
		return i.guarded(indexInBounds(index, base.length), "index out of range", func(next *Interpreter) {
			next.bind(inst, next.load(base.location.element(index, inst.Type()), inst.Type()))
		}), true
	case *ssa.MakeSlice:
		return i.makeSlice(inst), true
	case *ssa.Slice:
		return i.slice(inst), true
	case *ssa.MakeInterface:
		i.bind(inst, &runtimeValue{boxed: i.resolveExpression(inst.X), dynamicType: inst.X.Type()})
	case *ssa.ChangeInterface:
		i.bind(inst, i.resolveExpression(inst.X))
	case *ssa.Call:
		builtin, ok := inst.Call.Value.(*ssa.Builtin)
		if !ok {
			return nil, false
		}
		switch builtin.Name() {
		case "len", "cap":
			base, _ := i.sequence(inst.Call.Args[0])
			result := base.length
			if builtin.Name() == "cap" {
				result = base.capacity
			}
			i.bind(inst, result)
		case "append":
			return i.appendSlice(inst), true
		case "ssa:wrapnilchk":
			receiver := i.resolveRuntime(inst.Call.Args[0])
			return i.guarded(nonnil(receiver.location), "nil pointer passed to value method", func(next *Interpreter) {
				next.bind(inst, receiver)
			}), true
		default:
			panic("analysis: unsupported builtin " + builtin.Name())
		}
	default:
		return nil, false
	}
	return []Interpreter{*i}, true
}

func (i *Interpreter) index(value ssa.Value) expr {
	return i.fold(convert(i.resolveExpression(value), symbolic.IntType))
}

func indexInBounds(index, length expr) expr {
	return both(binary(index, symbolic.GE, intValue(0)), binary(index, symbolic.LT, length))
}

func (i *Interpreter) sequence(value ssa.Value) (*runtimeValue, types.Type) {
	switch t := value.Type().Underlying().(type) {
	case *types.Slice:
		return i.resolveRuntime(value), t.Elem()
	case *types.Pointer:
		array := t.Elem().Underlying().(*types.Array)
		length := intValue(array.Len())
		return &runtimeValue{location: i.resolveRuntime(value).location, length: length, capacity: length}, array.Elem()
	case *types.Array:
		length := intValue(t.Len())
		return &runtimeValue{length: length, capacity: length}, t.Elem()
	default:
		panic(fmt.Sprintf("analysis: unsupported sequence %s", t))
	}
}

func (i *Interpreter) makeSlice(inst *ssa.MakeSlice) []Interpreter {
	length, capacity := i.index(inst.Len), i.index(inst.Cap)
	states := i.guarded(both(binary(length, symbolic.GE, intValue(0)), binary(length, symbolic.LE, capacity)), "invalid slice length or capacity", func(next *Interpreter) {})
	var result []Interpreter
	for _, state := range states {
		if state.Status != Running {
			result = append(result, state)
			continue
		}
		result = append(result, state.boundedSlice(capacity, func(next *Interpreter) {
			next.bind(inst, &runtimeValue{location: next.allocate(), length: length, capacity: capacity})
		})...)
	}
	return result
}

func (i *Interpreter) boundedSlice(length expr, success func(*Interpreter)) []Interpreter {
	states := i.guarded(binary(length, symbolic.LE, intValue(maxSliceLength)), "slice capacity limit reached", success)
	for n := range states {
		if states[n].Status == Panicked {
			states[n].Status = LimitReached
		}
	}
	return states
}

func (i *Interpreter) slice(inst *ssa.Slice) []Interpreter {
	base, elem := i.sequence(inst.X)
	low, high, maxIndex := intValue(0), base.length, base.capacity
	if inst.Low != nil {
		low = i.index(inst.Low)
	}
	if inst.High != nil {
		high = i.index(inst.High)
	}
	if inst.Max != nil {
		maxIndex = i.index(inst.Max)
	}
	conditions := []expr{binary(low, symbolic.GE, intValue(0)), binary(low, symbolic.LE, high),
		binary(high, symbolic.LE, maxIndex), binary(maxIndex, symbolic.LE, base.capacity)}
	if _, ok := inst.X.Type().Underlying().(*types.Pointer); ok {
		conditions = append(conditions, nonnil(base.location))
	}
	return i.guarded(both(conditions...), "slice bounds out of range or nil array pointer", func(next *Interpreter) {
		next.bind(inst, &runtimeValue{
			location: base.location.element(low, elem), length: next.fold(binary(high, symbolic.SUB, low)),
			capacity: next.fold(binary(maxIndex, symbolic.SUB, low)),
		})
	})
}

func (i *Interpreter) appendSlice(inst *ssa.Call) []Interpreter {
	base, elem := i.sequence(inst.Call.Args[0])
	added, _ := i.sequence(inst.Call.Args[1])
	length := i.fold(binary(base.length, symbolic.ADD, added.length))
	fits := i.fold(binary(length, symbolic.LE, base.capacity))
	var states []Interpreter
	for _, reuse := range []bool{true, false} {
		next := i.clone()
		guard := fits
		if !reuse {
			guard = negate(fits)
		}
		if !next.restrict(guard) {
			continue
		}
		states = append(states, next.boundedSlice(length, func(state *Interpreter) {
			// Read from a snapshot so append handles overlapping source and destination.
			source := state.cells.Clone()
			loc, capacity := base.location, base.capacity
			if !reuse {
				loc = state.allocate()
				capacity = length
				state.copySlice(source, loc, base.location, base.length, elem)
			}
			state.copySlice(source, loc.element(base.length, elem), added.location, added.length, elem)
			state.bind(inst, &runtimeValue{location: loc, length: length, capacity: capacity})
		})...)
	}
	return states
}

func (i *Interpreter) copySlice(source *memory.SymbolicMemory, dst, src address, length expr, elem types.Type) {
	if literal, ok := length.(*symbolic.IntConstant); ok {
		for index := int64(0); index < literal.BigIntValue().Int64(); index++ {
			position := intValue(index)
			i.store(dst.element(position, elem), elem, readValue(source, src.element(position, elem), elem, i.fold))
		}
		return
	}
	for index := int64(0); index < maxSliceLength; index++ {
		position := intValue(index)
		destination := dst.element(position, elem)
		guard := i.fold(binary(position, symbolic.LT, length))
		value := readValue(source, src.element(position, elem), elem, i.fold)
		i.store(destination, elem, selectValue(guard, value, i.load(destination, elem)))
	}
}

func selectValue(when, yes, no expr) expr {
	if v, ok := yes.(*runtimeValue); ok {
		other := no.(*runtimeValue)
		result := *v
		if v.location.root != nil {
			result.location.root = conditionalValue{when, v.location.root, other.location.root}
			result.location.offset = conditionalValue{when, v.location.offset, other.location.offset}
			if v.length != nil {
				result.length = conditionalValue{when, v.length, other.length}
				result.capacity = conditionalValue{when, v.capacity, other.capacity}
			}
		}
		if v.elements != nil {
			result.elements = make([]expr, len(v.elements))
			for j := range result.elements {
				result.elements[j] = selectValue(when, v.elements[j], other.elements[j])
			}
		}
		return &result
	}
	return conditionalValue{when, yes, no}
}

func (i *Interpreter) call(inst *ssa.Call) {
	common := &inst.Call
	args := make([]expr, 0, len(common.Args)+1)
	function := common.StaticCallee()
	if common.IsInvoke() {
		receiver := i.resolveRuntime(common.Value)
		if receiver.dynamicType == nil {
			i.Status, i.Diagnostic = Panicked, "nil interface method call"
			return
		}
		function = i.Analyser.Package.Prog.LookupMethod(receiver.dynamicType, common.Method.Pkg(), common.Method.Name())
		args = append(args, receiver.boxed)
	}
	if function == nil || len(function.Blocks) == 0 {
		panic(fmt.Sprintf("analysis: unsupported call %s", common))
	}
	if len(i.CallStack) >= maxCallDepth {
		i.Status, i.Diagnostic = LimitReached, "call depth limit reached"
		return
	}
	for _, arg := range common.Args {
		args = append(args, i.resolveExpression(arg))
	}
	frame := CallStackFrame{Function: function, CurrentBlock: function.Blocks[0], LocalMemory: make(map[string]expr)}
	for index, parameter := range function.Params {
		frame.LocalMemory[valueKey(parameter)] = args[index]
	}
	i.CallStack = append(i.CallStack, frame)
	if i.coverage != nil {
		i.coverage[controlFlowEdge{to: frame.CurrentBlock}] = true
	}
}
