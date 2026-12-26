-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Package
public import FixedChart.Sewing

@[expose] public section

/-! # Uncolored disks, single cones and cyclic vertex splitting
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open scoped Sym2
open Chain
variable {T : PeriodicTriangulation} {p : Patch T}

/-- The elementary vertex split of a triangulated sphere at two
distinct neighbors in the link. No sample, path or choice of color
enters the split. -/
def VertexSplitting (T : PeriodicTriangulation) : Prop :=
  ∀ {p : Patch T} (B : Frontier p) (E : Set (Sym2 T.V)) (O : Finset T.F),
    (∀ t ∈ O, ∀ j, T.triVerts t j ∈ B.D.inside ∪ B.D.boundary) →
    Cone B E O → ∀ x ∈ B.D.boundary, ∀ y ∈ B.D.boundary, x ≠ y →
      Nonempty (SplitTable B E O x y)

theorem Polygon.carries (M : Polygon p) : p.w.support ⊆ M.old := by
  intro t ht
  apply M.interior
  intro j
  apply M.B.D.inner
  have ht' := p.inside t ht
  have hd := arm_vertex_barycenter_le T t j
  have htri := dist_triangle (T.pos (T.triVerts t j)) (T.barycenter t) p.x
  simp only [dist_eq_norm] at htri
  linarith [p.edges,p.size,T.dMax_pos]

end
end FixedChart
