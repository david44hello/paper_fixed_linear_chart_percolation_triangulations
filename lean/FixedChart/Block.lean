-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Separation
public import FixedChart.Sphere
public import FixedChart.SplitPath

@[expose] public section

/-! # Vertex-deletion connectivity and oriented faces on a triangulated sphere
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open SimpleGraph
open _root_.FixedChart.Count
namespace Block

variable {V : Type} (G : SimpleGraph V)

def MaxBlock (A K : Set V) : Prop :=
  K ⊆ A ∧ Strong G K ∧ ∀ L, K ⊆ L → L ⊆ A → Strong G L → L ⊆ K

variable {G} {h : V}

variable (S : FiniteSphericalTriangulation)

end Block

end
end FixedChart
