-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Winding
public import FixedChart.Divide

@[expose] public section

/-! # The two simple cycles cut out by a proper excursion
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Winding

open Chain _root_.FixedChart.Count SimpleGraph
open scoped Sym2
variable {T : PeriodicTriangulation} {p : Patch T} {a b : T.V}
  {M : Polygon p} {q : T.G.Walk a b}

theorem deep_step (h : Proper M q) :
    ∃ v w, v ∈ M.B.D.inside ∧ T.G.Adj v w ∧ UsesStep q.support v w := by
  obtain ⟨v,hv,hi⟩ := h.2.2.2.2.2.2
  have hne : v ≠ b := fun e => Set.disjoint_left.mp M.B.D.disjoint hi (e.symm ▸ h.2.2.2.1)
  obtain ⟨w,hw,hs⟩ := exists_outgoing_step q hv hne
  exact ⟨v,w,hi,hw,hs⟩

theorem leaves_side (h : Proper M q) {u v : T.V} (hs : UsesStep q.support u v) :
    u ∉ M.B.D.boundary ∨ v ∉ M.B.D.boundary := by
  obtain ⟨z,w,hi,_,hz⟩ := deep_step h
  have hprop (i j k : T.V) (hij : UsesStep q.support i j) (hjk : UsesStep q.support j k) :
      (i ∉ M.B.D.boundary ∨ j ∉ M.B.D.boundary) ↔
      (j ∉ M.B.D.boundary ∨ k ∉ M.B.D.boundary) := by
    have hrev : UsesStep q.reverse.support k j := by
      rw [Walk.support_reverse]
      exact reverse_step hjk
    have hj := h.2.2.2.2.1 j (step_mem hij).2 (step_not_start h.1 hij)
      (step_not_start h.1.reverse hrev)
    have hn := Set.disjoint_left.mp M.B.D.disjoint hj
    exact ⟨fun _ => Or.inl hn,fun _ => Or.inr hn⟩
  exact (along_steps (fun i j => i ∉ M.B.D.boundary ∨ j ∉ M.B.D.boundary)
    q.support hprop z w u v hz hs).mp (Or.inl (Set.disjoint_left.mp M.B.D.disjoint hi))

theorem off_boundary (h : Proper M q) {u v : T.V} (hs : UsesStep q.support u v)
    {L : List T.V} (hb : ∀ z ∈ L, z ∈ M.B.D.boundary) : ¬ traversed L u v := by
  rintro (h'|h')
  · exact (leaves_side h hs).elim (fun hn => hn (hb _ (step_mem h').1))
      (fun hn => hn (hb _ (step_mem h').2))
  · exact (leaves_side h hs).elim (fun hn => hn (hb _ (step_mem h').2))
      (fun hn => hn (hb _ (step_mem h').1))

theorem off_cut (h : Proper M q) {u v : T.V} (hu : u ∈ M.B.D.boundary)
    (hv : v ∈ M.B.D.boundary) : ¬ traversed q.support u v := by
  rintro (hs|hs)
  · exact (leaves_side h hs).elim (· hu) (· hv)
  · exact (leaves_side h hs).elim (· hv) (· hu)

theorem simple_halves (h : Proper M q) (A : Arcs M.B a b) :
    jordan q A.left ∧ jordan A.right q := by
  have H (z : T.V) (hz : z ∈ q.support) (hb : z ∈ M.B.D.boundary) : z = a ∨ z = b := by
    by_contra! hn
    exact Set.disjoint_left.mp M.B.D.disjoint (h.2.2.2.2.1 z hz hn.1 hn.2) hb
  obtain ⟨v,hv,hi⟩ := h.2.2.2.2.2.2
  have hn := Set.disjoint_left.mp M.B.D.disjoint hi
  exact ⟨Or.inl ⟨h.2.1,h.1,A.lp,fun z hz hL => H z hz (A.lv z hL),v,hv,
    fun hl => hn (A.lv _ hl)⟩,
    Or.inr ⟨h.2.1,A.rp,h.1,fun z hR hz => H z hz (A.rv z hR),v,hv,
    fun hr => hn (A.rv _ hr)⟩⟩

theorem link_at_cut (h : Proper M q) (A : Arcs M.B a b) (D : Index T)
    (hc : ∀ f, current A.right A.left f = ∑ t ∈ M.old, triangle f (T.triVerts t)) :
    ∃ t j, UsesStep q.support (T.triVerts t (j+2)) (T.triVerts t (j+1)) ∧
      current A.right A.left (D.ray t) = 1 ∧
      current A.right A.left (D.ray (T.oppSpoke (t,j)).1) = 1 := by
  obtain ⟨v,w,hi,hw,hs⟩ := deep_step h
  obtain ⟨⟨t,j⟩,⟨hw',hv'⟩,_⟩ := T.edge_two_faces hw.symm
  change T.triVerts t (j+1) = w at hw'
  change T.triVerts t (j+2) = v at hv'
  have hn := Set.disjoint_left.mp M.B.D.disjoint hi
  have ha := D.away A.right A.left v (fun hh => hn (A.rv _ hh)) (fun hh => hn (A.lv _ hh))
  obtain ⟨u,hu,i,hv⟩ := (corner_pair (S := M.old)
    (M.covered v w hw (M.lifts v hi w hw))).1
  have hv₀ : current A.right A.left (D.ray u) = 1 := by
    rw [hc]
    simp [D.unit,hu]
  refine ⟨t,j,by rwa [hw',hv'],(ha t (j+2) u i hv' hv).trans hv₀,?_⟩
  have he := (BulkTransport.Dual.opposite T (t,j)).1.trans hv'
  exact (ha _ _ u i he hv).trans hv₀

end Winding
end
end FixedChart
