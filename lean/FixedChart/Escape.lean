-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Cut
public import FixedChart.CutUnique
public import FixedChart.Arm
public import FixedChart.Arcs

@[expose] public section

/-! # The opposite bank of a deep rim reaches the strict exterior
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open RingCount
open _root_.FixedChart.Count
variable {T : PeriodicTriangulation} {p : Patch T} {D : FixedChart.Disk p}
  {P : List T.V} {η ω : T.V → Bool} {l : T.Label} {c : Bool}

def Outside (D : FixedChart.Disk p) (v : T.V) := v ∉ D.inside ∪ D.boundary

def Escapes (D : FixedChart.Disk p) (η : T.V → Bool) (c : Bool) (v : T.V) : Prop :=
  ∃ z, Outside D z ∧ ∃ q : T.G.Walk v z, ∀ u ∈ q.support, η u = !c

/-- Every right-hand triangle along the visit has its third vertex
connected to the strict exterior by an opposite-color walk. -/
theorem facing_escapes (h : ComponentRimsStatement T) (hr : T.IsRimOfLabel η c l P)
    (he : Exits p P) (g : Excursion D P) {t : T.F} {j : Fin 3}
    (hs : UsesStep g.w.support (T.triVerts t (j+2)) (T.triVerts t (j+1))) :
    Escapes D η c (T.triVerts t j) := by
  obtain ⟨i,hx,hy⟩ := g.follows _ _ hs
  obtain ⟨v,hv,hfar⟩ := he
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hv
  let a : Fin P.length := ⟨k,hk⟩
  obtain ⟨u,b,hu,hu',_⟩ := hr.2.2.2.1 a
  have ho : Outside D (T.triVerts u b) := by
    intro hin
    have hu0 := D.outer _ hin
    have hd := T.tri_vertex_dist_le_dMax u (b+2) b
    have htri := dist_triangle (T.pos (T.triVerts u (b+2))) (T.pos (T.triVerts u b)) p.x
    simp only [dist_eq_norm] at htri
    rw [hu] at hd htri
    change 2*p.R < ‖T.pos P[a.val] - p.x‖ at hfar
    linarith only [hd,htri,hu0,hfar,p.size,p.edges,T.dMax_pos]
  exact ⟨_,ho,((h.1 η l hr.1).2.1 c P hr).1 i a t u j b hx.symm hy.symm hu hu'⟩

theorem Excursion.contained (g : Excursion D P) {v : T.V} (hv : v ∈ g.w.support) :
    v ∈ D.inside ∪ D.boundary := by
  by_cases ha : v = g.a
  · exact Or.inr (ha.symm ▸ g.start)
  by_cases hb : v = g.b
  · exact Or.inr (hb.symm ▸ g.finish)
  exact Or.inl (g.interior _ hv ha hb)

theorem Excursion.mono (g : Excursion D P) (hr : T.IsRimOfLabel η c l P) {v : T.V}
    (hv : v ∈ g.w.support) : η v = c := by
  apply hr.2.2.1
  by_cases he : v = g.b
  · obtain ⟨u,hs⟩ := incoming g.w hv (he.symm ▸ g.different.symm)
    obtain ⟨i,_,h⟩ := g.follows _ _ hs
    rw [← h]; exact List.getElem_mem _
  · obtain ⟨u,_,hs⟩ := exists_outgoing_step g.w hv he
    obtain ⟨i,h,_⟩ := g.follows _ _ hs
    rw [← h]; exact List.getElem_mem _

/-- A face adjacent to a visit in the core retains its original color
and all three positions inside the disk. -/
theorem core_face (he : Extends p ω η) (t : T.F) (ht : t ∈ p.w.support)
    (j : Fin 3) : ‖T.pos (T.triVerts t j) - p.x‖ < p.R/4 ∧
      T.triVerts t j ∈ D.inside ∧ η (T.triVerts t j) = ω (T.triVerts t j) := by
  have hp := p.inside t ht
  have hb := arm_vertex_barycenter_le T t j
  have htri := dist_triangle (T.pos (T.triVerts t j)) (T.barycenter t) p.x
  simp only [dist_eq_norm] at htri
  have hq : ‖T.pos (T.triVerts t j) - p.x‖ < p.R/4 := by
    linarith [p.edges,p.size,T.dMax_pos]
  exact ⟨hq,D.inner _ (by linarith [p.edges,p.size,T.dMax_pos]),
    he.2 _ (by linarith [p.edges,p.size,T.dMax_pos])⟩

end
end FixedChart
