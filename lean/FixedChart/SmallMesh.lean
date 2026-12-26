-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import Mathlib
public import FixedChart.Defs
public import CriticalCharts.Measurable
public import CriticalCharts.CutoffFinite

@[expose] public section

/-! # Rescaling a test to a unit-spacing patch
Version 1. The squared weight budget is uniform in the mesh. -/

set_option autoImplicit false

open PercolationRSW BulkTransport CriticalCharts
open scoped ComplexConjugate Classical

namespace FixedChart
noncomputable section

private theorem mesh_coeff_bound (T : PeriodicTriangulation) {μ : ℂ}
    (hμ : ‖μ‖ < 1) (t : T.F) :
    ‖qCoeff (T.triPos t) + μ * conj (pCoeff (T.triPos t))‖ ≤ 2 * T.dMax := by
  have hd : triDiam (T.triPos t) ≤ T.dMax :=
    max_le (T.tri_vertex_dist_le_dMax t 1 2)
      (max_le (T.tri_vertex_dist_le_dMax t 2 0)
        (T.tri_vertex_dist_le_dMax t 0 1))
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_conj]
  have hm := mul_le_mul_of_nonneg_right hμ.le (norm_nonneg (pCoeff (T.triPos t)))
  linarith only [hm, hd, norm_pCoeff_add_norm_qCoeff_le (T.triPos t)]

private theorem mesh_inside {x z : ℂ} {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (hz : (ε : ℂ) * z ∈ Metric.ball x s) :
    ‖z - x / (ε : ℂ)‖ < 6 * s / ε / 5 := by
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have he : (ε : ℂ) * z - x = (z - x / (ε : ℂ)) * (ε : ℂ) := by
    rw [sub_mul, div_mul_cancel₀ _ hεc, mul_comm (ε : ℂ) z]
  rw [Metric.mem_ball, dist_eq_norm, he, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hε] at hz
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 5), lt_div_iff₀ hε]
  linarith only [hz, hs]

/-- The deterministic rescaling in Proposition 6.1. The real test permits
conjugation of the U field without changing its sampled values. -/
theorem small_mesh {T : PeriodicTriangulation} {x : ℂ} {s : ℝ} (hs : 0 < s)
    {g : ℂ → ℝ} (hg : IsTest x s g) {μ : ℂ} (hμ : ‖μ‖ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → 100*T.dMax*ε ≤ 6*s →
      ∃ p : Patch T, p.d = T.dMax ∧ p.x = x / (ε : ℂ) ∧ p.R = 6*s/ε ∧
        budget p ≤ B ∧ ∀ ω l, weighted (T := T) p.w ω l = fieldQ T ε μ g ω l := by
  obtain ⟨C, hC, hbox⟩ := patch_box T x hs
  have hK : IsCompact (tsupport g) := hg.2.1
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.1.continuous.continuousOn
  refine ⟨C * (M * (2 * T.dMax)) ^ 2, mul_nonneg hC (sq_nonneg _), ?_⟩
  intro ε hε hε' hsize
  obtain ⟨S, hS⟩ := test_support T hs hg hε hε'
  change ∀ t ∉ S, sample T ε g t = 0 at hS
  let W (t : T.F) : ℂ := (ε : ℂ) * sample T ε g t *
    (qCoeff (T.triPos t) + μ * conj (pCoeff (T.triPos t)))
  have hW (t : T.F) (ht : W t ≠ 0) : t ∈ S := by
    by_contra hn
    exact ht (by simp only [W, hS t hn, mul_zero, zero_mul])
  let w : T.F →₀ ℂ := Finsupp.onFinset S W hW
  have hw (t : T.F) : w t = W t := rfl
  have hts (t : T.F) (ht : t ∈ w.support) :
      (ε : ℂ) * T.barycenter t ∈ tsupport g := by
    apply subset_tsupport g
    change g ((ε : ℂ) * T.barycenter t) ≠ 0
    intro hz
    exact (Finsupp.mem_support_iff.mp ht) (by
      simp only [hw, W, sample, hz, Complex.ofReal_zero, mul_zero, zero_mul])
  have hball (t : T.F) (ht : t ∈ w.support) :
      (ε : ℂ) * T.barycenter t ∈ Metric.ball x s :=
    hg.2.2 (hts t ht)
  let p : Patch T :=
    { d := T.dMax
      x := x / (ε : ℂ)
      R := 6 * s / ε
      w := w
      edges := le_rfl
      size := (le_div_iff₀ hε).mpr hsize
      inside := fun t ht => mesh_inside hs hε (hball t ht) }
  refine ⟨p, rfl, rfl, rfl, ?_, ?_⟩
  · obtain ⟨A, hA, hcover⟩ := hbox ε hε hε'
    have hsub : w.support ⊆ A := by
      intro t ht
      exact hcover t (bary_patch
        (Metric.ball_subset_ball (by linarith only [hs] : s ≤ 6 * s) (hball t ht)))
    have hcard : (w.support.card : ℝ) ≤ C * ε ^ (-2 : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans hA
    have hbound (t : T.F) (ht : t ∈ w.support) :
        ‖w t‖ ≤ ε * M * (2 * T.dMax) := by
      have hgt : ‖sample T ε g t‖ ≤ M := by
        rw [sample, Complex.norm_real]
        exact hM _ (hts t ht)
      rw [hw]
      unfold W
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hgt hε.le)
        (mesh_coeff_bound T hμ t) (norm_nonneg _)
        (mul_nonneg hε.le ((norm_nonneg _).trans hgt))
    change (∑ t ∈ w.support, ‖w t‖ ^ 2) ≤ C * (M * (2 * T.dMax)) ^ 2
    calc
      _ ≤ ∑ _t ∈ w.support, (ε * M * (2 * T.dMax)) ^ 2 :=
        Finset.sum_le_sum fun t ht =>
          pow_le_pow_left₀ (norm_nonneg _) (hbound t ht) 2
      _ = (w.support.card : ℝ) * (ε * M * (2 * T.dMax)) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ C * ε ^ (-2 : ℝ) * (ε * M * (2 * T.dMax)) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = C * (M * (2 * T.dMax)) ^ 2 := by
        rw [Real.rpow_neg hε.le, Real.rpow_two]
        field_simp
  · intro ω l
    have hwS : w.support ⊆ S := by
      intro t ht
      exact hW t (Finsupp.mem_support_iff.mp ht)
    change (∑ t ∈ w.support, w t * conj (T.Zval ω l t)) =
      (ε : ℂ) * (T.QfieldInf (sample T ε g) ω l +
        μ * conj (T.UfieldInf (sample T ε g) ω l))
    trans ∑ t ∈ S, w t * conj (T.Zval ω l t)
    · apply Finset.sum_subset hwS
      intro t _ ht
      have hz : w t = 0 := by
        by_contra hn
        exact ht (Finsupp.mem_support_iff.mpr hn)
      rw [hz, zero_mul]
    · rw [PeriodicTriangulation.QfieldInf, PeriodicTriangulation.UfieldInf,
        tsum_eq_sum (s := S) (fun t ht => by simp only [hS t ht, zero_mul]),
        tsum_eq_sum (s := S) (fun t ht => by simp only [hS t ht, zero_mul]),
        map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [hw, W, sample, map_mul, Complex.conj_ofReal]
      ring

end
end FixedChart
