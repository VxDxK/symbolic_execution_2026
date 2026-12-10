package internal

import (
	"fmt"
	"go/token"
	"go/types"

	"github.com/ebukreev/go-z3/z3"
	"symbolic-execution-course/internal/memory"
	"symbolic-execution-course/internal/symbolic"
	"symbolic-execution-course/internal/translator"
)

type expr = symbolic.SymbolicExpression

type runtimeValue struct {
	location         address
	length, capacity expr
	elements         []expr
	boxed            expr
	dynamicType      types.Type
	text             string
}

type address struct {
	root, offset expr
}

func (v *runtimeValue) Type() symbolic.ExpressionType { return symbolic.RefType }
func (v *runtimeValue) String() string {
	if v.location.root != nil {
		return fmt.Sprintf("%s[%s]", v.location.root, v.location.offset)
	}
	if v.boxed != nil {
		return v.boxed.String()
	}
	if v.elements != nil {
		return fmt.Sprint(v.elements)
	}
	return v.text
}
func (v *runtimeValue) Accept(symbolic.Visitor) interface{} {
	panic("analysis: aggregate requires a scalar projection")
}

type conditionalValue struct {
	condition, yes, no expr
}

func (v conditionalValue) Type() symbolic.ExpressionType { return v.yes.Type() }
func (v conditionalValue) String() string {
	return fmt.Sprintf("if %s then %s else %s", v.condition, v.yes, v.no)
}
func (v conditionalValue) Accept(visitor symbolic.Visitor) interface{} {
	return v.condition.Accept(visitor).(z3.Bool).IfThenElse(v.yes.Accept(visitor).(z3.Value), v.no.Accept(visitor).(z3.Value))
}

type translatedValue struct {
	expression expr
	value      z3.Value
}

func (v *translatedValue) Type() symbolic.ExpressionType       { return v.expression.Type() }
func (v *translatedValue) String() string                      { return v.expression.String() }
func (v *translatedValue) Accept(symbolic.Visitor) interface{} { return v.value }

func scalarZ3(trans *translator.Z3Translator, value expr) z3.Value {
	v, err := trans.TranslateExpression(value)
	if err != nil {
		panic(err)
	}
	return v.(z3.Value)
}

func intValue(n int64) expr { return symbolic.NewIntConstant(n) }
func nullRoot() expr        { return symbolic.NewTypedIntConstant(0, symbolic.Uint64Type) }
func convert(value expr, kind symbolic.ExpressionType) expr {
	if value.Type() == kind {
		return value
	}
	return symbolic.NewConversion(value, kind)
}
func binary(left expr, op symbolic.BinaryOperator, right expr) expr {
	return symbolic.NewBinaryOperation(left, right, op)
}
func both(conditions ...expr) expr { return symbolic.NewLogicalOperation(conditions, symbolic.AND) }
func nonnil(loc address) expr      { return binary(loc.root, symbolic.NE, nullRoot()) }

func zeroGoValue(typ types.Type) expr {
	switch t := typ.Underlying().(type) {
	case *types.Pointer:
		return &runtimeValue{location: address{nullRoot(), intValue(0)}}
	case *types.Slice:
		return &runtimeValue{location: address{nullRoot(), intValue(0)}, length: intValue(0), capacity: intValue(0)}
	case *types.Struct, *types.Array:
		return aggregate(typ, func(_ int, typ types.Type, _ int64) expr { return zeroGoValue(typ) })
	case *types.Interface:
		return &runtimeValue{}
	case *types.Basic:
		switch {
		case t.Info()&types.IsString != 0:
			return &runtimeValue{}
		case t.Info()&types.IsBoolean != 0:
			return symbolic.NewBoolConstant(false)
		case t.Info()&types.IsFloat != 0:
			return symbolic.NewFloatConstant(0)
		}
	}
	return symbolic.NewTypedIntConstant(0, expressionType(typ))
}

func aggregate(typ types.Type, element func(int, types.Type, int64) expr) *runtimeValue {
	var values []expr
	switch t := typ.Underlying().(type) {
	case *types.Struct:
		values = make([]expr, t.NumFields())
		var offset int64
		for i := range values {
			field := t.Field(i).Type()
			values[i] = element(i, field, offset)
			offset += width(field)
		}
	case *types.Array:
		values = make([]expr, t.Len())
		for i := range values {
			values[i] = element(i, t.Elem(), int64(i)*width(t.Elem()))
		}
	}
	return &runtimeValue{elements: values}
}

func width(typ types.Type) int64 {
	switch t := typ.Underlying().(type) {
	case *types.Pointer:
		return 3
	case *types.Slice:
		return 5
	case *types.Struct:
		var size int64
		for i := 0; i < t.NumFields(); i++ {
			size += width(t.Field(i).Type())
		}
		return max(size, 1)
	case *types.Array:
		return max(t.Len()*width(t.Elem()), 1)
	default:
		return 1
	}
}

func (loc address) plus(offset expr) address {
	return address{loc.root, binary(loc.offset, symbolic.ADD, offset)}
}
func (loc address) element(index expr, t types.Type) address {
	return loc.plus(binary(index, symbolic.MUL, intValue(width(t))))
}
func readValue(heap *memory.SymbolicMemory, loc address, typ types.Type, simplify func(expr) expr) expr {
	read := func(delta int64, kind symbolic.ExpressionType, zeroInput bool) expr {
		return simplify(heap.ReadCell(loc.root, simplify(loc.plus(intValue(delta)).offset), kind, zeroInput))
	}
	switch t := typ.Underlying().(type) {
	case *types.Pointer, *types.Slice:
		low, high := read(0, symbolic.Uint32Type, false), read(1, symbolic.Uint64Type, true)
		root := simplify(binary(high, symbolic.BIT_OR, convert(low, symbolic.Uint64Type)))
		v := &runtimeValue{location: address{root, read(2, symbolic.IntType, true)}}
		if _, ok := t.(*types.Slice); ok {
			// Incoming descriptors use bounded lengths and initially have cap == len.
			initial := binary(high, symbolic.EQ, nullRoot())
			isNil := binary(root, symbolic.EQ, nullRoot())
			length := read(3, symbolic.IntType, false)
			capacity := read(4, symbolic.IntType, true)
			size := binary(length, symbolic.BIT_AND, intValue(31))
			// An encoded capacity of zero marks an incoming descriptor.
			unset := binary(capacity, symbolic.EQ, intValue(0))
			v.length = simplify(conditionalValue{isNil, intValue(0), conditionalValue{both(initial, unset), size, length}})
			v.capacity = simplify(conditionalValue{isNil, intValue(0), conditionalValue{both(initial, unset), size, binary(capacity, symbolic.SUB, intValue(1))}})
		}
		return v
	case *types.Struct, *types.Array:
		return aggregate(typ, func(_ int, typ types.Type, offset int64) expr {
			return readValue(heap, loc.plus(intValue(offset)), typ, simplify)
		})
	case *types.Basic:
		if t.Info()&types.IsString != 0 {
			return &runtimeValue{}
		}
		return read(0, expressionType(typ), false)
	default:
		panic(fmt.Sprintf("analysis: unsupported stored type %s", typ))
	}
}

func (i *Interpreter) store(loc address, typ types.Type, value expr) {
	write := func(delta int64, value expr, zeroInput bool) {
		i.cells.WriteCell(loc.root, i.fold(loc.plus(intValue(delta)).offset), i.fold(value), zeroInput)
	}
	switch t := typ.Underlying().(type) {
	case *types.Pointer, *types.Slice:
		v := value.(*runtimeValue)
		write(0, convert(v.location.root, symbolic.Uint32Type), false)
		write(1, binary(v.location.root, symbolic.BIT_AND, symbolic.NewTypedIntConstant(-1<<32, symbolic.Uint64Type)), true)
		write(2, v.location.offset, true)
		if _, ok := t.(*types.Slice); ok {
			write(3, v.length, false)
			write(4, binary(v.capacity, symbolic.ADD, intValue(1)), true)
		}
	case *types.Array, *types.Struct:
		aggregate(typ, func(index int, field types.Type, offset int64) expr {
			i.store(loc.plus(intValue(offset)), field, value.(*runtimeValue).elements[index])
			return nil
		})
	case *types.Basic:
		if t.Info()&types.IsString == 0 {
			write(0, value, false)
		}
	default:
		panic(fmt.Sprintf("analysis: unsupported stored type %s", typ))
	}
}

func (i *Interpreter) compareValues(left, right expr, op token.Token) expr {
	a, b := left.(*runtimeValue), right.(*runtimeValue)
	var equal expr
	switch {
	case a.location.root != nil && b.location.root != nil:
		equal = binary(a.location.root, symbolic.EQ, b.location.root)
		if a.length == nil && b.length == nil {
			equal = both(equal, binary(a.location.offset, symbolic.EQ, b.location.offset))
		}
	case a.elements != nil && b.elements != nil:
		equal = symbolic.NewBoolConstant(true)
		for index, value := range a.elements {
			other := b.elements[index]
			comparison := expr(nil)
			if _, composite := value.(*runtimeValue); composite {
				comparison = i.compareValues(value, other, token.EQL)
			} else {
				comparison = binary(value, symbolic.EQ, other)
			}
			equal = both(equal, comparison)
		}
	case a.dynamicType == nil && b.dynamicType == nil:
		equal = symbolic.NewBoolConstant(a.text == b.text)
	case a.dynamicType == nil || b.dynamicType == nil || !types.Identical(a.dynamicType, b.dynamicType):
		equal = symbolic.NewBoolConstant(false)
	default:
		if _, composite := a.boxed.(*runtimeValue); composite {
			equal = i.compareValues(a.boxed, b.boxed, token.EQL)
		} else {
			equal = binary(a.boxed, symbolic.EQ, b.boxed)
		}
	}
	if op == token.NEQ {
		return negate(equal)
	}
	if op != token.EQL {
		panic(fmt.Sprintf("analysis: unsupported comparison %s", op))
	}
	return equal
}
