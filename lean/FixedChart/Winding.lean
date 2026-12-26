-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.VertexSplit

@[expose] public section

/-! # Winding numbers of polygonal cycles on a plane triangulation
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Winding
open Chain _root_.FixedChart.Count

variable {T : PeriodicTriangulation} {p : Patch T} {a b : T.V}

/-- Two paths from a to b in the boundary. The second path traverses
the complementary arc in reverse. -/
structure Arcs (B : Frontier p) (a b : T.V) where
  start : ℕ
  len : ℕ
  short : len < B.cycle.length
  first : B.atIndex start = a
  last : B.atIndex (start+len) = b
  left : T.G.Walk a b
  right : T.G.Walk a b
  lp : left.IsPath
  rp : right.IsPath
  lv : ∀ z ∈ left.support, z ∈ B.D.boundary
  rv : ∀ z ∈ right.support, z ∈ B.D.boundary
  meet : ∀ z ∈ left.support, z ∈ right.support → z = a ∨ z = b
  step : ∀ i < len, UsesStep left.support (B.atIndex (start+i)) (B.atIndex (start+i+1))
  mass : ∀ f, walk f left.support = across f (fun i => B.atIndex (start+i)) len
  total : ∀ f, walk f left.support - walk f right.support =
    across f (fun i => B.atIndex (start+i)) B.cycle.length

end Winding
end
end FixedChart
