package internal

import (
	"go/constant"
	"go/types"
	"math"
	"sort"

	"github.com/ebukreev/go-z3/z3"
	"golang.org/x/tools/go/ssa"
	"symbolic-execution-course/internal/symbolic"
)

type floatWitnesses struct {
	solver     *z3.Solver
	parameters []z3.Float
	values     []z3.Float
	models     []*z3.Model
	next       int
}

func (a *Analyser) newFloatWitnesses(function *ssa.Function) *floatWitnesses {
	ctx := a.Z3Translator.GetContext().(*z3.Context)
	probes := &floatWitnesses{}
	for _, parameter := range function.Params {
		if typ, ok := parameter.Type().Underlying().(*types.Basic); ok && typ.Kind() == types.Float64 {
			variable := symbolic.NewSymbolicVariable(parameter.Name(), symbolic.Float64Type)
			probes.parameters = append(probes.parameters, scalarZ3(a.Z3Translator, variable).(z3.Float))
		}
	}
	if len(probes.parameters) == 0 || len(probes.parameters) > 2 {
		return nil
	}

	seeds := []float64{1, 0, -1, 2, -2, 10, -10, math.Inf(1), math.NaN()}
	var constants []float64
	for _, block := range function.Blocks {
		for _, instruction := range block.Instrs {
			for _, operand := range instruction.Operands(nil) {
				literal, ok := (*operand).(*ssa.Const)
				if ok && literal.Value != nil && literal.Value.Kind() == constant.Float {
					value, _ := constant.Float64Val(literal.Value)
					constants = append(constants, value)
				}
			}
		}
	}
	sort.Float64s(constants)
	for index, value := range constants {
		if index > 0 && value != constants[index-1] {
			seeds = append(seeds, constants[index-1]/2+value/2)
		}
		seeds = append(seeds, value)
	}
	seen := make(map[uint64]bool)
	for _, value := range seeds {
		bits := math.Float64bits(value)
		if !seen[bits] {
			seen[bits] = true
			probes.values = append(probes.values, ctx.FromFloat64(value, ctx.FloatSort(11, 53)))
		}
		if len(probes.values) >= 20 {
			break
		}
	}
	probes.solver = z3.NewSolver(ctx)
	return probes
}

func (w *floatWitnesses) matching(formula z3.Bool) *z3.Model {
	if w == nil {
		return nil
	}
	matches := func(model *z3.Model) bool {
		result, _ := model.Eval(formula, true).(z3.Bool).AsBool()
		return result
	}
	for _, model := range w.models {
		if matches(model) {
			return model
		}
	}
	// Probe a small set of exact IEEE-754 assignments before the general SMT query.
	count := len(w.values)
	limit := count
	if len(w.parameters) == 2 {
		limit = count * 3
	}
	for w.next < limit {
		index := w.next
		w.next++
		w.solver.Push()
		w.solver.Assert(w.parameters[0].Eq(w.values[index%count]))
		if len(w.parameters) == 2 {
			w.solver.Assert(w.parameters[1].Eq(w.values[index/count]))
		}
		sat, err := w.solver.Check()
		var model *z3.Model
		if err == nil && sat {
			model = w.solver.Model()
		}
		w.solver.Pop()
		if model != nil {
			w.models = append(w.models, model)
			if matches(model) {
				return model
			}
		}
	}
	return nil
}
