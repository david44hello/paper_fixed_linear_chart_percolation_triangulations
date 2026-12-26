module
public import CriticalCharts.Zero

@[expose] public section

/-! # Localization in canonical coordinates
Version 1. Work directly with the excess quadratic in the original
coordinates. This avoids changing the lattice or its choice of periods. -/

open PercolationRSW
open scoped ComplexConjugate

namespace CriticalCharts
noncomputable section

theorem mobius_gap (z w : ℂ) :
    ‖1 - z * conj w‖ ^ 2 - ‖z-w‖ ^ 2 = (1 - ‖z‖^2) * (1 - ‖w‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

theorem inside_sq {z : ℂ} (hz : ‖z‖ < 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [norm_nonneg z]

theorem mobius_lt {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖z - w‖ < ‖1 - z * conj w‖ := by
  have h := mul_pos (inside_sq hz) (inside_sq hw)
  rw [← mobius_gap] at h
  nlinarith [norm_nonneg (z-w), norm_nonneg (1-z*conj w)]

private theorem kill {w a : ℂ} (hw : ‖w‖ < 1) (h : a + w^2 * conj a = 0) : a = 0 := by
  by_contra hn
  have he := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg, norm_mul, norm_pow, Complex.norm_conj] at he
  nlinarith [mul_pos (inside_sq hw) (norm_pos_iff.mpr hn)]

private theorem factor {q p : ℝ} {β w : ℂ} (hw : ‖w‖ < 1)
    (h : β + ((p + q : ℝ) : ℂ) * w + conj β * w^2 = 0) :
    ∃ t : ℝ, t * (1 + ‖w‖ ^ 2) = p + q ∧ β = -(t : ℂ) * w := by
  let t := (p+q) / (1 + ‖w‖^2)
  have ht : t * (1 + ‖w‖^2) = p+q := div_mul_cancel₀ _ (by positivity)
  refine ⟨t, ht, ?_⟩
  rw [neg_mul, ← add_eq_zero_iff_eq_neg]
  apply kill hw
  rw [← ht, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
    Complex.sq_norm, ← Complex.mul_conj] at h
  rw [map_add, map_mul, Complex.conj_ofReal]
  linear_combination h

private theorem complete_square {q p t : ℝ} {β w : ℂ}
    (ht : t * (1 + ‖w‖ ^ 2) = p + q) (hb : β = -(t : ℂ) * w) (z : ℂ) :
    q + ‖z‖ ^ 2 * p + 2 * (conj z * β).re =
    (t - p) * (1 - ‖z‖ ^ 2) + t * ‖z - w‖ ^ 2 := by
  rw [hb]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im] at ht ⊢
  linear_combination -ht

private theorem factor_cross {q p t : ℝ} {β w : ℂ}
    (ht : t * (1 + ‖w‖ ^ 2) = p + q) (hb : β = -(t : ℂ) * w) (z : ℂ) :
    β + ((p + q : ℝ) : ℂ) * z + conj β * z^2 =
    t * (z - w) * (1 - z * conj w) := by
  rw [hb, ← ht, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
    Complex.sq_norm, ← Complex.mul_conj, map_mul, map_neg, Complex.conj_ofReal]
  ring

private theorem cancel_gap {t c L R Z W : ℝ}
    (hlt : L < R) (hZ : 0 < Z) (hgap : R^2 - L^2 = Z * W)
    (hpos : 0 ≤ L) (h : t * L * R ≤ c * Z + t * L^2) :
    (t * W - c) * L ≤ c * R := by
  apply le_of_mul_le_mul_right _ hZ
  have hmul := mul_le_mul_of_nonneg_right h (by linarith : 0 ≤ R + L)
  nlinarith only [hmul, congrArg (fun x => t * L * x) hgap]

variable {T : PeriodicTriangulation}

theorem normalized_at_root {w : ℂ} {t : ℝ} (hw : ‖w‖ < 1)
    (ht : t * (1 + ‖w‖ ^ 2) = (T.Ap - theta T) + (T.Aq - theta T))
    (hb : T.Apq + theta₂ T = -(t : ℂ) * w) :
    normalized T w = t - (T.Ap - theta T) := by
  unfold normalized excess
  rw [complete_square ht hb, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, add_zero, mul_div_cancel_right₀ _ (inside_sq hw).ne']

/-- The microscopic disk bound from the original-coordinate moment
inequality. Neither the lattice nor its fundamental cell is transformed. -/
theorem localize {w z : ℂ} (hw : Canonical T w) (hz : ‖z‖ < 1)
    (hx : 0 ≤ normalized T w) (hm : ‖crossDensity T z‖ ≤ excess T z) :
    ‖relative w z‖ ≤ diskRadius T w := by
  obtain ⟨t, ht, hb⟩ := factor hw.1 (show T.Apq + theta₂ T +
    (((T.Ap - theta T) + (T.Aq - theta T) : ℝ) : ℂ) * w +
    conj (T.Apq + theta₂ T) * w ^ 2 = 0 from hw.2.1)
  have hn := normalized_at_root hw.1 ht hb
  have hs : t * (1 - ‖w‖^2) = 2 * normalized T w + Real.sqrt 3 := by
    linarith [T.Ap_sub_Aq]
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have ht0 : 0 < t := pos_of_mul_pos_left (by rw [hs]; positivity) (inside_sq hw.1).le
  unfold crossDensity excess at hm
  rw [factor_cross ht hb, complete_square ht hb, ← hn, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0] at hm
  have h := cancel_gap (mobius_lt hz hw.1) (inside_sq hz) (mobius_gap z w)
    (norm_nonneg (z - w)) hm
  rw [hs, show 2 * normalized T w + Real.sqrt 3 - normalized T w =
    normalized T w + Real.sqrt 3 by ring] at h
  rw [relative, norm_div, diskRadius,
    div_le_div_iff₀ (norm_pos_iff.mpr (denom_ne hw.1 hz)) (by positivity), mul_comm]
  exact h

private theorem coefficient_bound {p q : ℝ} {β : ℂ} (h : q < p)
    (hx : ∀ z : ℂ, 0 ≤ q + ‖z‖^2 * p + 2 * (conj z * β).re) :
    2 * ‖β‖ < p + q := by
  have hq : 0 ≤ q := by simpa using hx 0
  have hp : 0 < p := hq.trans_lt h
  have hv := hx (-β / (p : ℂ))
  rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp,
    map_div₀, map_neg, Complex.conj_ofReal, div_mul_eq_mul_div, neg_mul, mul_comm (conj β),
    Complex.mul_conj, ← Complex.sq_norm, neg_div, Complex.neg_re, Complex.div_ofReal_re,
    Complex.ofReal_re] at hv
  field_simp at hv
  nlinarith [sq_pos_of_pos (sub_pos.mpr h)]

private theorem big_root {p q : ℝ} {β : ℂ} (h : 2 * ‖β‖ < p + q) :
    ∃ t : ℝ, ‖β‖ < t ∧ t ^ 2 - (p + q) * t + ‖β‖ ^ 2 = 0 := by
  let Δ := (p+q)^2 - 4*‖β‖^2
  have hΔ : 0 < Δ := by
    dsimp [Δ]
    nlinarith [norm_nonneg β]
  refine ⟨(p+q+Real.sqrt Δ)/2, by linarith [Real.sqrt_pos.mpr hΔ], ?_⟩
  have hs := Real.sq_sqrt hΔ.le
  dsimp [Δ] at hs
  nlinarith only [hs]

/-- The larger scalar root gives a disk root without a division by the
cross term, which might be zero. -/
private theorem scalar_to_disk {p q t : ℝ} {β : ℂ} (ht : ‖β‖ < t)
    (he : t ^ 2 - (p + q) * t + ‖β‖ ^ 2 = 0) :
    ∃ w : ℂ, ‖w‖ < 1 ∧ t * (1 + ‖w‖^2) = p+q ∧ β = -(t : ℂ) * w := by
  have ht0 := (norm_nonneg β).trans_lt ht
  refine ⟨-β / (t : ℂ), ?_, ?_, ?_⟩
  · rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    exact (div_lt_one ht0).mpr ht
  · rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    field_simp
    linarith
  · have hne : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    field_simp

/-- Theorem 2.13(1), disk-root and minimizer assertions. The only input
is global nonnegativity of the original unnormalized excess. -/
theorem canonical_exists (hx : ∀ z : ℂ, 0 ≤ excess T z) : ∃ w, Canonical T w := by
  have hg : T.Aq - theta T < T.Ap - theta T := by
    linarith [T.Ap_sub_Aq, show 0 < Real.sqrt 3 by positivity]
  have h := coefficient_bound (β := T.Apq + theta₂ T) hg hx
  obtain ⟨t, ht, he⟩ := big_root h
  have hpos := (norm_nonneg _).trans_lt ht
  obtain ⟨w, hw, ht', hb⟩ := scalar_to_disk ht he
  refine ⟨w, hw, ?_, ?_, ?_⟩
  · unfold crossDensity
    rw [factor_cross ht' hb, sub_self, mul_zero, zero_mul]
  · intro z hz hz'
    unfold crossDensity at hz'
    rw [factor_cross ht' hb] at hz'
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz').resolve_right
      (denom_ne hw hz))).resolve_left (by exact_mod_cast hpos.ne'))
  · intro z hz hne
    rw [normalized_at_root hw ht' hb, normalized, lt_div_iff₀ (inside_sq hz)]
    unfold excess
    rw [complete_square ht' hb]
    exact lt_add_of_pos_right _ (mul_pos hpos (sq_pos_of_pos
      (norm_pos_iff.mpr (sub_ne_zero.mpr hne))))

end
end CriticalCharts
