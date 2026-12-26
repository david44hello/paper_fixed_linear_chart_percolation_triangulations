-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import Mathlib
public import FixedChart.Defs
public import FixedChart.Finite
public import CriticalCharts.SupportBox
public import PercolationRSW.TriangleArea

@[expose] public section

set_option autoImplicit false

open BulkTransport PercolationRSW
open scoped Classical ComplexConjugate

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation}

/-- A uniform bound on the number of supported faces at bounded radius.
Translate a supported face into the fundamental domain, using the same
translation on the entire support. -/
theorem support_card_bound (T : PeriodicTriangulation) (R₀ : ℝ) (hR₀ : 0 < R₀) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : Patch T, p.R ≤ R₀ → p.w.support.card ≤ N := by
  let M := T.fundFaces.sup' T.fundFaces_nonempty (fun t => ‖T.barycenter t‖)
  have hfund (u : T.F) (hu : u ∈ T.fundFaces) : ‖T.barycenter u‖ ≤ M :=
    Finset.le_sup' (s := T.fundFaces) (f := fun t => ‖T.barycenter t‖) hu
  have hM : 0 ≤ M := by
    obtain ⟨u, hu⟩ := T.fundFaces_nonempty
    exact (norm_nonneg _).trans (hfund u hu)
  obtain ⟨_, _, hbox⟩ := BulkTransport.patch_box T 0
    (R := R₀ + M) (add_pos_of_pos_of_nonneg hR₀ hM)
  obtain ⟨s, _, hs⟩ := hbox 1 zero_lt_one le_rfl
  refine ⟨s.card + 1, Nat.succ_pos _, ?_⟩
  intro p hp
  refine le_trans ?_ (Nat.le_succ s.card)
  rcases p.w.support.eq_empty_or_nonempty with hempty | ⟨t₀, ht₀⟩
  · simp [hempty]
  obtain ⟨⟨a, u⟩, ⟨hu, he⟩, _⟩ := T.fundFaces_tile t₀
  change T.shiftF a u = t₀ at he
  have hbase : T.shiftF (-a) t₀ = u := by
    have hz : -a + a = (0, 0) := by ext <;> simp
    rw [← he, ← T.shiftF_add, hz, T.shiftF_zero]
  have hinv : Function.LeftInverse (T.shiftF a) (T.shiftF (-a)) := by
    intro t
    have hz : a + -a = (0, 0) := by ext <;> simp
    rw [← T.shiftF_add, hz, T.shiftF_zero]
  refine Finset.card_le_card_of_injOn (T.shiftF (-a)) ?_ hinv.injective.injOn
  intro t ht
  have hdiff : T.barycenter (T.shiftF (-a) t) - T.barycenter u =
      (T.barycenter t - p.x) - (T.barycenter t₀ - p.x) := by
    rw [← hbase]
    simp only [PeriodicTriangulation.barycenter, triBarycenter,
      PeriodicTriangulation.triPos, T.shiftF_verts, T.shiftV_pos]
    ring
  have hnear := norm_le_norm_sub_add (T.barycenter (T.shiftF (-a) t))
    (T.barycenter u)
  rw [hdiff] at hnear
  refine hs _ (BulkTransport.bary_patch ?_)
  simp only [Complex.ofReal_one, one_mul, Metric.mem_ball, dist_eq_norm, sub_zero]
  linarith only [hnear, norm_sub_le (T.barycenter t - p.x)
    (T.barycenter t₀ - p.x), hfund u hu, p.inside t ht, p.inside t₀ ht₀,
    hp, hR₀, hM]

private theorem norm_Zval_le_three (η : T.V → Bool) (l : T.Label) (t : T.F) :
    ‖T.Zval η l t‖ ≤ 3 := by
  unfold PeriodicTriangulation.Zval
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin 3, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, norm_pow, omega3_norm, one_pow, one_mul]
      split <;> simp
    _ = 3 := by norm_num [Fin.sum_univ_three]

private theorem initial_weighted_sq (p : Patch T) (η : T.V → Bool) (l : T.Label) :
    ‖weighted (T := T) p.w η l‖ ^ 2 ≤
      budget p * ((p.w.support.card : ℝ) * 3 ^ 2) := by
  have hnorm : ‖weighted (T := T) p.w η l‖ ≤
      ∑ t ∈ p.w.support, ‖p.w t‖ * 3 := by
    unfold weighted
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro t _
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (norm_Zval_le_three (T := T) η l t)
      (norm_nonneg _)
  calc
    _ ≤ (∑ t ∈ p.w.support, ‖p.w t‖ * 3) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ budget p * (∑ _t ∈ p.w.support, (3 : ℝ) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq p.w.support
        (fun t => ‖p.w t‖) (fun _ => (3 : ℝ))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The deterministic initial bound for the scale induction in Section 4,
uniform in the center, edge bound, weights and configuration. -/
theorem initial_bound (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (R₀ : ℝ) (hR₀ : 0 < R₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Patch T, p.R ≤ R₀ → ∀ ω : T.V → Bool,
      localMax p ω ≤ C * Real.sqrt (budget p) := by
  obtain ⟨N, hN, hcard⟩ := support_card_bound T R₀ hR₀
  refine ⟨3 * (N : ℝ), by positivity, ?_⟩
  intro p hp ω
  obtain ⟨η, _, s, _, he⟩ := attained hc rsw p ω
  let f := weighted (T := T) p.w η
  let a := s.filter (fun l => f l ≠ 0)
  have ha : a.card ≤ p.w.support.card :=
    contributing_card p η a (fun _ hl => (Finset.mem_filter.mp hl).2)
  have hs : (∑ l ∈ a, ‖f l‖ ^ 2) = ∑ l ∈ s, ‖f l‖ ^ 2 := by
    refine Finset.sum_subset (Finset.filter_subset _ s) ?_
    intro l hl hn
    have hz : f l = 0 := by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hl, h⟩)
    simp [hz]
  have hbudget : 0 ≤ budget p := by
    unfold budget
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpN : (p.w.support.card : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr (hcard p hp)
  have haN : (a.card : ℝ) ≤ (N : ℝ) :=
    Nat.cast_le.mpr (ha.trans (hcard p hp))
  have hsq : localMax p ω ^ 2 ≤ (3 * (N : ℝ) * Real.sqrt (budget p)) ^ 2 := by
    calc
      localMax p ω ^ 2 = ∑ l ∈ a, ‖f l‖ ^ 2 := he.trans hs.symm
      _ ≤ ∑ _l ∈ a, budget p * ((p.w.support.card : ℝ) * 3 ^ 2) :=
        Finset.sum_le_sum fun l _ => initial_weighted_sq p η l
      _ = (a.card : ℝ) * (budget p * ((p.w.support.card : ℝ) * 3 ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (budget p * ((N : ℝ) * 3 ^ 2)) :=
        mul_le_mul haN
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpN (sq_nonneg _)) hbudget)
          (by positivity) (by positivity)
      _ = (3 * (N : ℝ) * Real.sqrt (budget p)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hbudget]
        ring
  have hm : 0 ≤ localMax p ω := Real.sqrt_nonneg _
  have hb : 0 ≤ 3 * (N : ℝ) * Real.sqrt (budget p) := by positivity
  simpa only [Real.sqrt_sq hm, Real.sqrt_sq hb] using Real.sqrt_le_sqrt hsq

end
end FixedChart
