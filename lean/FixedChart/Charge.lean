-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Arm
public import FixedChart.RingWalk
public import FixedChart.Degree
public import FixedChart.Compare

@[expose] public section

/-! # Charging distinct rim labels to edges at an annular separator
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace RingCount
variable {T : PeriodicTriangulation} {p : Patch T} {η ω : T.V → Bool}

theorem ring_agree (hc : VertexCovered T) (he : Extends p ω η) :
    ∀ v ∈ ring p, η v = ω v := by
  intro v hv
  apply he.2
  linarith [(ring_mem hc p v).mp hv |>.2, radius_pos p, p.edges, T.dMax_pos]

theorem cross_rim (hc : VertexCovered T) {P : List T.V} {l : T.Label} {c : Bool}
    (hP : T.IsRimOfLabel η c l P) (hout : ∃ v ∈ P, 2*p.R < ‖T.pos v - p.x‖)
    (hw : weighted (T := T) p.w η l ≠ 0) :
    Count.Crosses (graph p c η) (inner p) (outer p) {v | v.val ∈ P} := by
  obtain ⟨v,hv,hfar⟩ := hout
  have htag : ∃ t ∈ p.w.support, T.Zval η l t ≠ 0 := by
    by_contra! h
    apply hw
    exact Finset.sum_eq_zero (fun t ht => by simp [h t ht])
  obtain ⟨t,ht,hz⟩ := htag
  obtain ⟨i,j,hu,_⟩ := hP.2.2.2.2 t (faces_iff.mp (Dual.active_of_Z hz).2)
  have hb := arm_vertex_barycenter_le T t (j+2)
  rw [hu] at hb
  have hin : ‖T.pos P[i.val] - p.x‖ < 35*p.R/100 := by
    have htri := dist_triangle (T.pos P[i.val]) (T.barycenter t) p.x
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at htri
    linarith only [htri, hb, p.inside t ht, p.edges, p.size, radius_pos p]
  have hw' : IsVertexWalk T.G P := by
    intro k hk
    let a : Fin P.length := ⟨k, by omega⟩
    have hm : (a.val + 1) % P.length = k + 1 := Nat.mod_eq_of_lt hk
    simpa only [hm] using hP.2.1.2.2 a
  obtain ⟨w,hsub⟩ := walk_between_vertices hw' (List.getElem_mem i.isLt) hv
  obtain ⟨a,ha,b,hb',q,hq⟩ := walk_crosses hc (p := p) (ω := η) (c := c) w
    (fun z h => hP.2.2.1 z (hsub z h)) hin (by linarith [radius_pos p])
  exact ⟨a,ha,b,hb',q,fun z hz => hsub _ (hq z hz)⟩

variable {Δ : ℕ} {slot : T.V → T.V → Fin Δ}

/-- The outgoing edge slot separates two labels even if the crossing
paths use the same vertex. -/
theorem one_color (hc : VertexCovered T)
    (hinj : ∀ v u w, T.G.Adj v u → T.G.Adj v w → slot v u = slot v w → u = w)
    (s : Finset T.Label) (c : Bool)
    (hs : ∀ l ∈ s, ∃ P, T.IsRimOfLabel η c l P ∧ (∃ v ∈ P, 2*p.R < ‖T.pos v - p.x‖) ∧
      weighted (T := T) p.w η l ≠ 0) : s.card ≤ Δ * packing p c η := by
  choose P hp ho hw using fun l : ↥s => hs l.val l.property
  let U := fun l : ↥s => {v : ↥(ring p) | v.val ∈ P l}
  have hcross (l : ↥s) : Count.Crosses (graph p c η) (inner p) (outer p) (U l) :=
    cross_rim hc (hp l) (ho l) (hw l)
  have hnext (l : ↥s) (v : ↥(ring p)) (hv : v ∈ U l) :
      ∃ u, OnEdge (T := T) (P l) v.val u ∧ T.G.Adj v.val u :=
    edge_exists (hp l) hv
  choose next edge adj using hnext
  have hbound := Count.card_le_of_slots U hcross
    (fun l v hv => slot v.val (next l v hv)) (by
      intro l k v hl hk h
      have he := hinj _ _ _ (adj l v hl) (adj k v hk) h
      apply Subtype.ext
      exact edge_unique (hp l) (hp k) (edge l v hl) (he.symm ▸ edge k v hk))
  simpa only [packing, Nat.card_eq_fintype_card, Fintype.card_coe] using hbound

theorem charge_labels (hc : VertexCovered T)
    (hinj : ∀ v u w, T.G.Adj v u → T.G.Adj v w → slot v u = slot v w → u = w)
    (he : Extends p ω η) (s : Finset T.Label)
    (hs : ∀ l ∈ s, Leaves p η l ∧ weighted (T := T) p.w η l ≠ 0) :
    s.card ≤ count Δ p ω := by
  have h : ∀ l ∈ s, ∃ c P, T.IsRimOfLabel η c l P ∧ ∃ v ∈ P, 2*p.R < ‖T.pos v - p.x‖ :=
    fun l hl => (hs l hl).1
  choose! color P hp ho using h
  unfold count
  rw [← packing_eq p true (ring_agree hc he), ← packing_eq p false (ring_agree hc he)]
  apply Count.card_le_twoColorBound s (fun l => color l = true)
  · apply one_color hc hinj
    intro l hl
    obtain ⟨hls,ht⟩ := Finset.mem_filter.mp hl
    exact ⟨P l,ht ▸ hp l hls,ho l hls,(hs l hls).2⟩
  · apply one_color hc hinj
    intro l hl
    obtain ⟨hls,ht⟩ := Finset.mem_filter.mp hl
    have hf : color l = false := Bool.eq_false_iff.mpr ht
    exact ⟨P l,hf ▸ hp l hls,ho l hls,(hs l hls).2⟩

theorem many_subset (hc : VertexCovered T)
    (hinj : ∀ v u w, T.G.Adj v u → T.G.Adj v w → slot v u = slot v w → u = w)
    (p : Patch T) (K : ℕ) : many p K ⊆ {ω | K < count Δ p ω} := by
  rintro ω ⟨η,he,s,hk,hs⟩
  exact hk.trans_le (charge_labels hc hinj he s hs)

end RingCount

end
end FixedChart
