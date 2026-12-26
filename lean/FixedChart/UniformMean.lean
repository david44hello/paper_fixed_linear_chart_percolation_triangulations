-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import Mathlib

@[expose] public section

open Filter MeasureTheory
open scoped Topology BigOperators Classical
namespace FixedChart
noncomputable section

/-- Convergence in probability controlled by a tight count and a residual
maximum, upgraded to convergence of the mean using the second moment. -/
theorem uniform_mean {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (N : ℕ → Ω → ℕ) (bad : ℕ → ℝ → Set Ω)
    (hY : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, 0 ≤ Y n ω)
    (hi : ∀ᶠ n in atTop, Integrable (Y n) P ∧ Integrable (fun ω => (Y n ω)^2) P)
    (hb : ∃ B : ℝ, ∀ᶠ n in atTop, (∫ ω, (Y n ω)^2 ∂P) ≤ B)
    (ht : ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ᶠ n in atTop, P {ω | K < N n ω} ≤ ENNReal.ofReal δ)
    (hp : ∀ ξ : ℝ, 0 < ξ → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in atTop, P (bad n ξ) ≤ ENNReal.ofReal δ)
    (hdom : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ∀ ξ : ℝ, 0 < ξ → ω ∉ bad n ξ →
      Y n ω ≤ N n ω * (2*ξ)^2) :
    Tendsto (fun n => ∫ ω, Y n ω ∂P) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := hb
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  let a := η / (4 * (|B|+1))
  have ha : 0 < a := by unfold a; positivity
  have hab : a * B ≤ η/4 := by
    calc
      a * B ≤ a * (|B| + 1) := mul_le_mul_of_nonneg_left (by linarith [le_abs_self B]) ha.le
      _ = η/4 := by unfold a; field_simp
  let δ := a * η / 8
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨K,hK⟩ := ht δ hδ
  let ξ := Real.sqrt (η / (16 * (K+1 : ℝ)))
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hs : (K : ℝ) * (2 * ξ)^2 ≤ η / 4 := by
    calc
      _ ≤ (K+1 : ℝ) * (2*ξ)^2 := by gcongr; linarith
      _ = η / 4 := by
        unfold ξ
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp
        <;> ring
  filter_upwards [hY, hi, hB, hK, hp ξ hξ δ hδ, hdom] with n hn hin hbn hkn hpn hd
  let E := toMeasurable P ({ω | K < N n ω} ∪ bad n ξ)
  have hm : MeasurableSet E := measurableSet_toMeasurable _ _
  have he : P.real E ≤ δ + δ := by
    have h : P E ≤ ENNReal.ofReal δ + ENNReal.ofReal δ := by
      unfold E
      rw [measure_toMeasurable]
      exact (measure_union_le _ _).trans (add_le_add hkn hpn)
    rw [← ENNReal.ofReal_add hδ.le hδ.le] at h
    simpa only [Measure.real, ENNReal.toReal_ofReal (add_nonneg hδ.le hδ.le)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  let Z := E.indicator (fun _ => (1/a : ℝ))
  have hg : ∀ᵐ ω ∂P, Y n ω ≤ η / 4 + a * (Y n ω)^2 + Z ω := by
    filter_upwards [hd] with ω hω
    by_cases hmem : ω ∈ E
    · rw [show Z ω = 1/a from Set.indicator_of_mem hmem _]
      have hy : Y n ω ≤ a * (Y n ω)^2 + 1/a := by
        apply le_of_mul_le_mul_left _ ha
        rw [mul_add, mul_one_div_cancel ha.ne']
        nlinarith [sq_nonneg (a * Y n ω - 1/2)]
      linarith
    · have hnot : ω ∉ {ω | K < N n ω} ∪ bad n ξ :=
        fun h => hmem (subset_toMeasurable P _ h)
      have hnk : N n ω ≤ K := le_of_not_gt (fun h => hnot (Or.inl h))
      have hsmall := (hω ξ hξ (fun h => hnot (Or.inr h))).trans
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnk) (sq_nonneg _)).trans hs)
      rw [show Z ω = 0 from Set.indicator_of_notMem hmem _]
      linarith [mul_nonneg ha.le (sq_nonneg (Y n ω))]
  have hZ : Integrable Z P := (integrable_const _).indicator hm
  have hb' := integral_mono_ae hin.1
    (((integrable_const _).add (hin.2.const_mul a)).add hZ) hg
  simp only [Pi.add_apply] at hb'
  have hsum : Integrable (fun ω => η/4 + a * Y n ω ^ 2) P :=
    (integrable_const (η/4)).add (hin.2.const_mul a)
  rw [integral_add hsum hZ,
      integral_add (integrable_const (η/4)) (hin.2.const_mul a),
      integral_const_mul, integral_const, probReal_univ, one_smul,
      show (∫ ω, Z ω ∂P) = P.real E * (1/a) from
        (integral_indicator_const _ hm).trans (smul_eq_mul _ _)] at hb'
  have hlast : P.real E * (1/a) ≤ η/4 := by
    refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 1/a)).trans ?_
    unfold δ
    field_simp
    <;> linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg_of_ae hn)]
  linarith [(mul_le_mul_of_nonneg_left hbn ha.le).trans hab]

end
end FixedChart
