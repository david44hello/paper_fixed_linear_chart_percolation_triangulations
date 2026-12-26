-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Failures
public import FixedChart.DiskEvent
public import FixedChart.Escape

@[expose] public section

/-! # Exclusion of three walks with shared distant ends
Version 1. -/

set_option autoImplicit false

open PercolationRSW SimpleGraph

namespace FixedChart
noncomputable section

/-- Stop at the first vertex reaching radius `s - p.d`. The edge bound
ensures that every retained vertex is strictly within radius `s`. -/
private theorem trim_to_failure_radius {T : PeriodicTriangulation}
    (p : Patch T) (a : T.V) (s : ℝ) {v z : T.V} (w : T.G.Walk v z)
    (hin : ‖T.pos v - T.pos a‖ < s)
    (hout : s ≤ ‖T.pos z - T.pos a‖) :
    ∃ (b : T.V) (q : T.G.Walk v b),
      s - p.d ≤ ‖T.pos b - T.pos a‖ ∧
      ∀ t ∈ q.support, t ∈ w.support ∧ ‖T.pos t - T.pos a‖ < s := by
  revert hin hout
  induction w with
  | nil =>
    intro hin hout
    exact (not_lt_of_ge hout hin).elim
  | @cons x y z e w ih =>
    intro hx hz
    rcases le_or_gt (s - p.d) ‖T.pos x - T.pos a‖ with hstop | hnear
    · refine ⟨x, Walk.nil, hstop, ?_⟩
      intro t ht
      simp only [Walk.support_nil, List.mem_singleton] at ht
      subst t
      exact ⟨Walk.start_mem_support (Walk.cons e w), hx⟩
    · have hy : ‖T.pos y - T.pos a‖ < s := by
        have htri := dist_triangle (T.pos y) (T.pos x) (T.pos a)
        simp only [dist_eq_norm] at htri
        linarith only [htri, T.edge_dist_le_dMax e.symm, p.edges, hnear]
      obtain ⟨b, q, hb, hq⟩ := ih hy hz
      refine ⟨b, Walk.cons e q, hb, ?_⟩
      intro t ht
      rw [Walk.support_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨Walk.start_mem_support (Walk.cons e w), hx⟩
      · exact ⟨List.mem_cons_of_mem x (hq t ht).1, (hq t ht).2⟩

/-- A walk visiting the closed disk and ending outside it has a suffix
starting immediately after its last visit. The first vertex of this
suffix is at most one edge length beyond the disk. -/
theorem tripod_suffix {T : PeriodicTriangulation}
    (p : Patch T) (a : T.V) (r : ℝ) {v z : T.V} (w : T.G.Walk v z)
    (hin : ∃ t ∈ w.support, ‖T.pos t - T.pos a‖ ≤ r)
    (hout : r < ‖T.pos z - T.pos a‖) :
    ∃ (b : T.V) (q : T.G.Walk b z) (l : T.G.Walk v b),
      w = l.append q ∧
      ‖T.pos b - T.pos a‖ ≤ r + p.d ∧
      ∀ t ∈ q.support, r < ‖T.pos t - T.pos a‖ := by
  classical
  revert hin hout
  induction w with
  | nil =>
    rintro ⟨t, ht, htr⟩ hout
    simp only [Walk.support_nil, List.mem_singleton] at ht
    subst t
    exact (not_lt_of_ge htr hout).elim
  | @cons x y z e w ih =>
    intro hin hout
    by_cases htail : ∃ t ∈ w.support, ‖T.pos t - T.pos a‖ ≤ r
    · obtain ⟨b, q, l, hl, hb, hq⟩ := ih htail hout
      refine ⟨b, q, Walk.cons e l, ?_, hb, hq⟩
      exact congrArg (fun w' : T.G.Walk y z => Walk.cons e w') hl
    · have hx : ‖T.pos x - T.pos a‖ ≤ r := by
        obtain ⟨t, ht, htr⟩ := hin
        rw [Walk.support_cons, List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact htr
        · exact (htail ⟨t, ht, htr⟩).elim
      refine ⟨y, w, Walk.cons e Walk.nil, rfl, ?_, ?_⟩
      · have htri := dist_triangle (T.pos y) (T.pos x) (T.pos a)
        simp only [dist_eq_norm] at htri
        linarith only [htri, T.edge_dist_le_dMax e.symm, p.edges, hx]
      · intro t ht
        exact not_le.mp (fun h => htail ⟨t, ht, h⟩)

/-- A terminal part avoiding the inner disk, with at most one edge
of slack at its starting vertex. -/
private theorem trim_start {T : PeriodicTriangulation} (p : Patch T) (a : T.V) (r : ℝ)
    {v z : T.V} (w : T.G.Walk v z) (hin : ‖T.pos v - T.pos a‖ ≤ r)
    (hout : r < ‖T.pos z - T.pos a‖) :
    ∃ (x : T.V) (q : T.G.Walk x z), ‖T.pos x - T.pos a‖ ≤ r+p.d ∧
      ∀ t ∈ q.support, t ∈ w.support ∧ r-p.d ≤ ‖T.pos t - T.pos a‖ := by
  obtain ⟨x,q,l,he,hx,hq⟩ := tripod_suffix p a r w ⟨v,w.start_mem_support,hin⟩ hout
  refine ⟨x,q,hx,fun t ht => ⟨?_,by linarith [hq t ht,p.edges,T.dMax_pos]⟩⟩
  rw [he,Walk.mem_support_append_iff]
  exact Or.inr ht

/-- Three monochromatic walks starting near a boundary vertex witness
collar failure whenever their shared vertices are all at distance at
least `s`. The walks may have common distant endpoints. -/
theorem witness_failure {T : PeriodicTriangulation} {p : Patch T}
    {D : FixedChart.Disk p} {ω η : T.V → Bool} (he : Extends p ω η)
    {a : T.V} (ha : a ∈ D.boundary) {u s : ℝ} (hu : 0 < u)
    (hus : 11*u*p.R < s) (hs : s ≤ p.R/4) (dsmall : p.d < u*p.R/100)
    {v z : Fin 3 → T.V} (w : ∀ i, T.G.Walk (v i) (z i)) (c : Fin 3 → Bool)
    (hinside : ∀ i, ∀ t ∈ (w i).support, t ∈ D.inside ∪ D.boundary)
    (hcol : ∀ i, ∀ t ∈ (w i).support, η t = c i)
    (hin : ∀ i, ‖T.pos (v i) - T.pos a‖ ≤ 10*u*p.R)
    (hout : ∀ i, s ≤ ‖T.pos (z i) - T.pos a‖)
    (hdis : ∀ i j, i ≠ j → ∀ t ∈ (w i).support, t ∈ (w j).support →
      s ≤ ‖T.pos t - T.pos a‖) :
    ω ∈ Collar.trimmed D (T.pos '' D.boundary) u s := by
  have hd : 0 < p.d := lt_of_lt_of_le T.dMax_pos p.edges
  have hR := RingCount.radius_pos p
  have hsep : 10*u*p.R + p.d < s := by
    rw [mul_assoc 10 u p.R]
    rw [mul_assoc 11 u p.R] at hus
    linarith only [mul_pos hu hR, hus, dsmall]
  let S (i : Fin 3) : Set T.V :=
    {t | t ∈ (w i).support ∧ ‖T.pos t - T.pos a‖ < s}
  refine ⟨T.pos a, ⟨a,ha,rfl⟩, D.far ha, D.outer a (Or.inr ha), S, ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro t hi hj
    exact (not_lt_of_ge (hdis i j hij t hi.1 hj.1)) hi.2
  · intro i
    obtain ⟨x,q,hx,hq⟩ := trim_start p a (10*u*p.R) (w i) (hin i)
      (by linarith only [hsep,hd,hout i])
    obtain ⟨b,g,hb,hg⟩ := trim_to_failure_radius p a s q (hx.trans_lt hsep) (hout i)
    refine ⟨x,b,g,c i,hx,hb,?_⟩
    intro t ht
    obtain ⟨ht',hlt⟩ := hg t ht
    obtain ⟨hw,h₀⟩ := hq t ht'
    have hupper := D.outer t (hinside i t hw)
    have hagree : η t = ω t :=
      he.2 t (by linarith only [hupper, hd])
    exact ⟨⟨hw,hlt⟩,hinside i t hw,h₀,by linarith only [hlt,hd],hagree.symm.trans (hcol i t hw)⟩

end
end FixedChart
