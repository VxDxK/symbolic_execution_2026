package internal

import (
	"container/heap"
	"fmt"
	"go/types"
	"sort"
	"symbolic-execution-course/internal/memory"

	"github.com/ebukreev/go-z3/z3"
	"golang.org/x/tools/go/ssa"
	ssabuilder "symbolic-execution-course/internal/ssa"
	"symbolic-execution-course/internal/symbolic"
	"symbolic-execution-course/internal/translator"
)

const maxAnalysisSteps = 10000
const solverTimeoutMilliseconds = 1000
const floatSolverTimeoutMilliseconds = 30000

type Analyser struct {
	Package        *ssa.Package
	StatesQueue    PriorityQueue
	PathSelector   PathSelector
	Results        []Interpreter
	Z3Translator   *translator.Z3Translator
	solver         *z3.Solver
	floatWitnesses *floatWitnesses
}

func Analyse(source string, functionName string) []Interpreter {
	function, err := ssabuilder.NewBuilder().ParseAndBuildSSA(source, functionName)
	if err != nil {
		panic(fmt.Sprintf("analysis: %v", err))
	}
	return analyseFunction(function)
}

func analyseFunction(function *ssa.Function) []Interpreter {
	if len(function.Blocks) == 0 {
		panic("analysis: function has no body")
	}
	a := &Analyser{Package: function.Pkg, PathSelector: &BfsPathSelector{}, Z3Translator: translator.NewZ3Translator()}
	ctx := a.Z3Translator.GetContext().(*z3.Context)
	timeout := uint(solverTimeoutMilliseconds)
	for _, param := range function.Params {
		if scalar, ok := param.Type().Underlying().(*types.Basic); ok && scalar.Kind() == types.Float64 {
			timeout = floatSolverTimeoutMilliseconds
		}
	}
	ctx.Config().SetUint("timeout", timeout)
	a.solver = z3.NewSolver(ctx)
	a.floatWitnesses = a.newFloatWitnesses(function)
	heapMemory := memory.NewSymbolicMemory()
	state := Interpreter{
		coverage: map[controlFlowEdge]bool{{to: function.Blocks[0]}: true},
		cells:    &heapMemory, Heap: &heapMemory, initialHeap: heapMemory.Clone(),
		Analyser:      a,
		PathCondition: symbolic.NewBoolConstant(true),
		pathFormula:   ctx.FromBool(true),
		CallStack: []CallStackFrame{{
			Function:     function,
			CurrentBlock: function.Blocks[0],
			LocalMemory:  make(map[string]symbolic.SymbolicExpression),
		}},
	}
	states := []Interpreter{state}
	for _, param := range function.Params {
		var next []Interpreter
		for _, current := range states {
			for _, value := range current.inputOptions(param.Name(), param.Type()) {
				branch := current.clone()
				branch.inputs = append(append([]expr(nil), current.inputs...), value)
				branch.frame().LocalMemory[valueKey(param)] = value
				next = append(next, branch)
			}
		}
		states = next
	}
	for _, state := range states {
		a.enqueue(state)
	}
	for steps := 0; a.StatesQueue.Len() > 0 && steps < maxAnalysisSteps; steps++ {
		current := heap.Pop(&a.StatesQueue).(*Item).value
		frame := current.frame()
		if frame.InstructionIndex >= len(frame.CurrentBlock.Instrs) {
			panic("analysis: block ended without a terminator")
		}
		for _, next := range current.interpretDynamically(frame.CurrentBlock.Instrs[frame.InstructionIndex]) {
			if next.Status == Running {
				a.enqueue(next)
			} else {
				a.Results = append(a.Results, next)
			}
		}
	}
	for a.StatesQueue.Len() > 0 {
		state := heap.Pop(&a.StatesQueue).(*Item).value
		state.Status = LimitReached
		state.Diagnostic = "global instruction limit reached"
		a.Results = append(a.Results, state)
	}
	return a.Results
}

func (a *Analyser) enqueue(state Interpreter) {
	heap.Push(&a.StatesQueue, &Item{value: state, priority: a.PathSelector.CalculatePriority(state)})
}

func (a *Analyser) feasible(condition z3.Bool) bool {
	if a.floatWitnesses.matching(condition) != nil {
		return true
	}
	a.solver.Push()
	defer a.solver.Pop()
	a.solver.Assert(condition)
	sat, err := a.solver.Check()
	if err != nil {
		panic(fmt.Sprintf("analysis: solver could not decide path: %v", err))
	}
	return sat
}

func (i *Interpreter) inputOptions(name string, typ types.Type) []expr {
	if iface, ok := typ.Underlying().(*types.Interface); ok {
		choices := []expr{&runtimeValue{}}
		scope := i.Analyser.Package.Pkg.Scope()
		names := scope.Names()
		sort.Strings(names)
		for _, nameInScope := range names {
			obj, ok := scope.Lookup(nameInScope).(*types.TypeName)
			if !ok {
				continue
			}
			named, ok := obj.Type().(*types.Named)
			if !ok || types.IsInterface(named) {
				continue
			}
			for _, concrete := range []types.Type{named, types.NewPointer(named)} {
				if types.Implements(concrete, iface) {
					choices = append(choices, &runtimeValue{dynamicType: concrete, boxed: i.inputValue(name, concrete)})
				}
			}
		}
		return choices
	}
	return []expr{i.inputValue(name, typ)}
}

func (i *Interpreter) inputValue(name string, typ types.Type) expr {
	root := func() expr {
		return convert(symbolic.NewSymbolicVariable(name+".root", symbolic.Uint32Type), symbolic.Uint64Type)
	}
	switch t := typ.Underlying().(type) {
	case *types.Pointer:
		return &runtimeValue{location: address{root(), intValue(0)}}
	case *types.Slice:
		loc := address{root(), intValue(0)}
		size := binary(symbolic.NewSymbolicVariable(name+".len", symbolic.IntType), symbolic.BIT_AND, intValue(maxSliceLength-1))
		spare := binary(symbolic.NewSymbolicVariable(name+".spare", symbolic.IntType), symbolic.BIT_AND, intValue(3))
		length := i.fold(conditionalValue{nonnil(loc), size, intValue(0)})
		capacity := i.fold(conditionalValue{nonnil(loc), binary(size, symbolic.ADD, spare), intValue(0)})
		offset := binary(symbolic.NewSymbolicVariable(name+".offset", symbolic.IntType), symbolic.BIT_AND, intValue(3))
		loc.offset = i.fold(conditionalValue{nonnil(loc), binary(offset, symbolic.MUL, intValue(width(t.Elem()))), intValue(0)})
		return &runtimeValue{location: loc, length: length, capacity: capacity}
	case *types.Struct, *types.Array:
		return aggregate(typ, func(index int, field types.Type, _ int64) expr {
			return i.inputValue(fmt.Sprintf("%s.%d", name, index), field)
		})
	case *types.Basic:
		if t.Info()&types.IsString != 0 {
			return &runtimeValue{}
		}
		return symbolic.NewSymbolicVariable(name, expressionType(typ))
	default:
		panic(fmt.Sprintf("analysis: unsupported input type %s", typ))
	}
}
