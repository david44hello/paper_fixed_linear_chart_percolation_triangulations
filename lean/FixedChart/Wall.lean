-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.EdgeTag

@[expose] public section

/-! # Finite occupied walls in the infinite plane
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

def FiniteWalls (T : PeriodicTriangulation) (ω : T.V → Bool) : Prop :=
  ∀ e ∈ T.occupiedDualEdges ω, ∃ L : Finset (Sym2 T.F),
    T.IsSimpleFiniteDualCircuit L ∧ (∀ e' ∈ L, e' ∈ T.occupiedDualEdges ω) ∧ e ∈ L

end
end FixedChart
