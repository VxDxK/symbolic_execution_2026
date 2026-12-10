package memory

import (
	"fmt"
	"symbolic-execution-course/internal/symbolic"
)

type cellRegion struct {
	kind      symbolic.ExpressionType
	zeroInput bool
}

type cellStorage struct {
	expression  symbolic.SymbolicExpression
	initialized int
}

func (mem *SymbolicMemory) AllocateObject() symbolic.SymbolicExpression {
	id := mem.family.nextAddress.Add(1)
	if id >= 1<<32 {
		panic("memory: object address space exhausted")
	}
	ref := symbolic.NewTypedIntConstant(int64(id<<32), symbolic.Uint64Type)
	mem.objects = append(mem.objects, ref)
	return ref
}

func (mem *SymbolicMemory) cellRegion(key cellRegion) cellStorage {
	region, ok := mem.cells[key]
	if ok && region.initialized == len(mem.objects) {
		return region
	}
	rootType := symbolic.ScalarType(symbolic.Uint64Type)
	indexType := symbolic.ScalarType(symbolic.IntType)
	zero := symbolic.SymbolicExpression(nil)
	if key.kind == symbolic.Float64Type {
		zero = symbolic.NewFloatConstant(0)
	} else {
		zero = zeroValue(symbolic.ScalarType(key.kind))
	}
	row := symbolic.NewConstantArray(indexType, zero)
	if !ok {
		if key.zeroInput {
			region.expression = symbolic.NewConstantArray(rootType, row)
		} else {
			name := fmt.Sprintf("@cells.%d.%s", mem.family.id, key.kind)
			region.expression = symbolic.NewArrayVariable(name, symbolic.ArraySort(rootType, symbolic.TypeOf(row)))
		}
	}
	for _, object := range mem.objects[region.initialized:] {
		region.expression = symbolic.NewArrayStore(region.expression, object, row)
	}
	region.initialized = len(mem.objects)
	mem.cells[key] = region
	return region
}

func (mem *SymbolicMemory) ReadCell(root, index symbolic.SymbolicExpression, kind symbolic.ExpressionType, zeroInput bool) symbolic.SymbolicExpression {
	region := mem.cellRegion(cellRegion{kind, zeroInput})
	return symbolic.NewArraySelect(symbolic.NewArraySelect(region.expression, root), index)
}

func (mem *SymbolicMemory) WriteCell(root, index, value symbolic.SymbolicExpression, zeroInput bool) {
	key := cellRegion{value.Type(), zeroInput}
	region := mem.cellRegion(key)
	row := symbolic.NewArraySelect(region.expression, root)
	region.expression = symbolic.NewArrayStore(region.expression, root, symbolic.NewArrayStore(row, index, value))
	mem.cells[key] = region
}
