-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Rectangle
public import PercolationRSW.PlanarGeometry

@[expose] public section

/-! # Trimming a half-plane walk to a clipped annular strip
Version 1. -/

set_option autoImplicit false

open PercolationRSW SimpleGraph

namespace FixedChart
noncomputable section
namespace Collar

/-- An edge with endpoints strictly on opposite sides of the outer
circle has a contact in its open segment. -/
private theorem trim_contact {z w : ℂ} {s : ℝ}
    (hz : ‖z‖ < s) (hw : s < ‖w‖) :
    ∃ p ∈ openSeg z w, ‖p‖ = s := by
  let f (t : ℝ) : ℂ := ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * w
  have hc : Continuous (fun t : ℝ => ‖f t‖) := by
    unfold f
    fun_prop
  have h0 : ‖f 0‖ < s := by simpa [f] using hz
  have h1 : s < ‖f 1‖ := by simpa [f] using hw
  have hmid : s ∈ (fun t : ℝ => ‖f t‖) '' Set.Icc (0 : ℝ) 1 :=
    intermediate_value_Icc (show (0 : ℝ) ≤ 1 from zero_le_one)
      hc.continuousOn ⟨h0.le, h1.le⟩
  obtain ⟨t, ht, he⟩ := hmid
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht.1 ?_
    intro heq
    subst t
    exact h0.ne he
  have ht1 : t < 1 := by
    refine lt_of_le_of_ne ht.2 ?_
    intro heq
    subst t
    exact h1.ne he.symm
  exact ⟨f t, ⟨t, ht0, ht1, rfl⟩, he⟩

/-- Reversing the parametrization preserves an inner dip. -/
private theorem trim_dips_rev {T : PeriodicTriangulation} {r : ℝ}
    {x y : T.V} (h : dips T r x y) : dips T r y x := by
  obtain ⟨z, ⟨t, ht, ht', he⟩, hz⟩ := h
  refine ⟨z, ⟨1 - t, sub_nonneg.mpr ht', sub_le_self _ ht, ?_⟩, hz⟩
  rw [he, sub_sub_cancel, add_comm]

/-- Every step of a prepended walk is its new initial step or a step
of the original walk. -/
private theorem trim_safe_cons {T : PeriodicTriangulation} {r : ℝ}
    {a b c : T.V} (e : T.G.Adj a b) (p : T.G.Walk b c)
    (he : ¬ dips T r a b)
    (hp : ∀ x y, Count.UsesStep p.support x y → ¬ dips T r x y) :
    ∀ x y, Count.UsesStep (Walk.cons e p).support x y → ¬ dips T r x y := by
  rintro x y ⟨l, m, h⟩
  rw [Walk.support_cons] at h
  cases l with
  | nil =>
    change a :: p.support = x :: y :: m at h
    have hb : p.support = b :: p.support.tail := by cases p <;> rfl
    rw [hb] at h
    obtain ⟨ha, ht⟩ := List.cons.inj h
    have hy := (List.cons.inj ht).1
    rw [← ha, ← hy]
    exact he
  | cons z l =>
    exact hp x y ⟨l, m, (List.cons.inj h).2⟩

/-- Working backwards from an exterior endpoint, either the source
is exterior, a strip has already been found, or a safe walk from the
source through the shell ends with an available outer crossing edge. -/
private theorem trim_suffix {T : PeriodicTriangulation} {n : ℂ} {r s : ℝ}
    (hs : r + 4*T.dMax < s) (hri : regular T r) (hso : regular T s)
    {u v : T.V} (q : T.G.Walk u v)
    (hpos : ∀ z ∈ q.support, positive T n z)
    (hv : s < ‖T.pos v‖) :
    s < ‖T.pos u‖ ∨
      (∃ w : Strip T n r s, ∀ z ∈ w.path.support, z ∈ q.support) ∨
      ∃ (b c : T.V) (p : T.G.Walk u b),
        (∀ z ∈ p.support, z ∈ q.support ∧ r < ‖T.pos z‖ ∧ ‖T.pos z‖ < s) ∧
        (∀ x y, Count.UsesStep p.support x y → ¬ dips T r x y) ∧
        T.G.Adj b c ∧ positive T n c ∧ s < ‖T.pos c‖ := by
  classical
  revert hpos hv
  induction q with
  | nil =>
    intro _ hv
    exact Or.inl hv
  | @cons x y v e q ih =>
    intro hpos hv
    rcases lt_or_gt_of_ne (Ne.symm (hso.1 x)) with hx | hx
    · exact Or.inl hx
    right
    have hxpos : positive T n x :=
      hpos x (Walk.start_mem_support (Walk.cons e q))
    have htail : ∀ z ∈ q.support, positive T n z :=
      fun z hz => hpos z (List.mem_cons_of_mem x hz)
    rcases ih htail hv with hy | ⟨w, hw⟩ | ⟨b, c, p, hp, hsafe, hbc, hc, hout⟩
    · -- The edge from x to y crosses the outer circle.
      right
      have hxr : r < ‖T.pos x‖ := by
        linarith only [hs, T.dMax_pos, hy, T.edge_dist_le_dMax e.symm,
          norm_le_norm_sub_add (T.pos y) (T.pos x)]
      refine ⟨x, y, Walk.nil, ?_, ?_, e, htail y (Walk.start_mem_support q), hy⟩
      · intro z hz
        simp only [Walk.support_nil, List.mem_singleton] at hz
        subst z
        exact ⟨Walk.start_mem_support (Walk.cons e q), hxr, hx⟩
      · rintro a b ⟨l, m, he⟩
        have hlen := congrArg List.length he
        simp only [Walk.support_nil, List.length_append, List.length_cons,
          List.length_nil] at hlen
        omega
    · -- A strip in the tail is also supported by the full walk.
      exact Or.inl ⟨w, fun z hz => List.mem_cons_of_mem x (hw z hz)⟩
    · by_cases hd : dips T r x y
      · -- The entering edge is recorded in the direction from y to x.
        left
        have hi : ∀ z ∈ p.support,
            positive T n z ∧ r < ‖T.pos z‖ ∧ ‖T.pos z‖ < s :=
          fun z hz => ⟨htail z (hp z hz).1, (hp z hz).2⟩
        obtain ⟨d, hdm, hdn⟩ :=
          trim_contact (hp b (Walk.end_mem_support p)).2.2 hout
        exact ⟨⟨y, b, p, x, c, hi, hsafe,
          ⟨e.symm, hxpos, trim_dips_rev hd⟩,
          ⟨hbc, hc, hout⟩, d, hdm, hdn⟩,
          fun z hz => List.mem_cons_of_mem x (hp z hz).1⟩
      · -- A safe edge extends the unfinished walk backwards.
        right
        have hxr : r < ‖T.pos x‖ := by
          refine lt_of_le_of_ne ?_ (Ne.symm (hri.1 x))
          apply le_of_not_gt
          intro hlt
          exact hd ⟨T.pos x, ⟨0, le_rfl, zero_le_one, by simp⟩, hlt⟩
        refine ⟨b, c, Walk.cons e p, ?_, trim_safe_cons e p hd hsafe,
          hbc, hc, hout⟩
        intro z hz
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ⟨Walk.start_mem_support (Walk.cons e q), hxr, hx⟩
        · exact ⟨List.mem_cons_of_mem x (hp z hz).1, (hp z hz).2⟩

/-- A positive walk from inside the inner circle to outside the outer
circle contains the support of a clipped strip. -/
theorem trim {T : PeriodicTriangulation} {n : ℂ} {r s : ℝ}
    (hr : 0 < r) (hs : r + 4*T.dMax < s) (hri : regular T r) (hso : regular T s)
    {u v : T.V} (q : T.G.Walk u v) (hpos : ∀ z ∈ q.support, positive T n z)
    (hu : ‖T.pos u‖ < r) (hv : s < ‖T.pos v‖) :
    ∃ w : Strip T n r s, ∀ z ∈ w.path.support, z ∈ q.support := by
  rcases trim_suffix hs hri hso q hpos hv with hout | hstrip | ⟨b, c, p, hp, _⟩
  · exfalso
    linarith only [hr, hs, T.dMax_pos, hu, hout]
  · exact hstrip
  · exact (not_lt_of_ge hu.le (hp u (Walk.start_mem_support p)).2.1).elim

end Collar

end
end FixedChart
