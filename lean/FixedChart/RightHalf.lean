-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.DivisionEdges
public import FixedChart.WindParity
public import FixedChart.PolygonSum

@[expose] public section

/-! # The right half of a polygon from the winding number
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Winding
open Chain _root_.FixedChart.Count
variable {T : PeriodicTriangulation} {p : Patch T} {a b : T.V}
  {M : Polygon p} {q : T.G.Walk a b}

/-- The crossing path faces the right polygon, and the listed boundary
arc runs in the other direction. -/
theorem divide_along (h : Proper M q) (A : Arcs M.B a b) (D : Index T)
    (hc : ∀ f, current A.right A.left f = ∑ t ∈ M.old, triangle f (T.triVerts t)) :
    Nonempty (Division M q) := by
  obtain ⟨h₁,h₂⟩ := simple_halves h A
  obtain ⟨R,d,hr,ho⟩ := D.simple _ _ h₁
  obtain ⟨L,e,hl,_⟩ := D.simple _ _ h₂
  have he : ∀ u v, UsesStep q.support u v → current q A.left (test u v) = 1 := by
    intro u v hw
    rw [current,walk_one h.1.support_nodup hw,walk_zero (off_boundary h hw A.lv),sub_zero]
  have hj : Jump D q A.left := fun t j hw => (D.jump _ _ _ _).trans (he _ _ hw)
  obtain ⟨rfl,rfl⟩ := signs h A D hc hj hr hl
  obtain ⟨hu,hi⟩ := partition A q D hc hr hl
  refine ⟨⟨A.start,A.len,A.short,A.first,A.last,R,L,hu,hi,
    fun t j hw => jumped A D hr (he _ _ hw),?_,ho,?_⟩⟩
  · intro i hlen
    have hw := A.step i hlen
    apply arc_incident A D hr (step_adjacency A.left hw)
    rw [current,walk_one A.lp.support_nodup hw,walk_zero
      (off_cut h (A.lv _ (step_mem hw).1) (A.lv _ (step_mem hw).2)),zero_sub]
  · intro f
    have hs := from_jumps q A.left R (by
      intro t j
      rw [← D.jump,hr,hr]) f
    simpa [current,A.mass] using hs.symm

end Winding
end
end FixedChart
