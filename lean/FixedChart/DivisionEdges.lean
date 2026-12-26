-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Bisect

@[expose] public section

/-! # Boundary incidences from the two signed jumps
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Winding

open Chain _root_.FixedChart.Count
open scoped Sym2
variable {T : PeriodicTriangulation} {p : Patch T} {a b : T.V}
  {M : Polygon p} {q : T.G.Walk a b} {R : Finset T.F}

theorem jumped (A : Arcs M.B a b) (D : Index T)
    (hr : ∀ t, current q A.left (D.ray t) = if t ∈ R then 1 else 0)
    {t : T.F} {j : Fin 3} (he : current q A.left
      (test (T.triVerts t (j+2)) (T.triVerts t (j+1))) = 1) :
    t ∈ R ∧ (T.oppSpoke (t,j)).1 ∉ R := by
  have h := (D.jump q A.left t j).trans he
  rw [hr,hr] at h
  split_ifs at h <;> first | omega | tauto

theorem arc_incident (A : Arcs M.B a b) (D : Index T)
    (hr : ∀ t, current q A.left (D.ray t) = if t ∈ R then 1 else 0)
    {u v : T.V} (h : T.G.Adj u v) (he : current q A.left (test u v) = -1) :
    facetEdge T R u v := by
  obtain ⟨⟨t,j⟩,⟨hv,hu⟩,_⟩ := T.edge_two_faces h.symm
  change T.triVerts t (j+2) = u at hu
  change T.triVerts t (j+1) = v at hv
  have h' := D.jump q A.left t j
  rw [hu,hv,he,hr,hr] at h'
  have hm : (T.oppSpoke (t,j)).1 ∈ R := by split_ifs at h' <;> first | omega | assumption
  have ho := BulkTransport.Dual.opposite T (t,j)
  exact ⟨_,hm,_,Sym2.eq_iff.mpr (Or.inr ⟨ho.2.trans hv,ho.1.trans hu⟩)⟩

end Winding
end
end FixedChart
