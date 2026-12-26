module
/- Adapted from [openai/math](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Probability/Voronoi/CardyFormula.lean).
Apache-2.0. See NOTICE for the source credit.
Version 1. Extracted the Jordan quad, parameter and integral results.
Ported to Lean 4.37.1 modules, omitting Voronoi-specific declarations. -/
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic
@[expose] public section

namespace OAI
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Cardy

def PositivelyOriented (D : Set ℂ) (γ : ℝ → ℂ) : Prop :=
  ∃ p ∈ D, ∃ H : ℝ × ℝ → ℂ,
    ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = γ t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      H (1, t) = p + Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = H (s, 1)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, H (s, t) ≠ p)

structure JordanQuadrilateral where
  domain : Set ℂ
  domain_open : IsOpen domain
  domain_connected : IsConnected domain
  domain_bounded : Bornology.IsBounded domain
  boundary : ℝ → ℂ
  boundary_continuous : ContinuousOn boundary (Icc 0 1)
  boundary_closed : boundary 0 = boundary 1
  boundary_injective : InjOn boundary (Ico 0 1)
  boundary_image : boundary '' Icc 0 1 = frontier domain
  boundary_positive : PositivelyOriented domain boundary
  tb : ℝ
  tc : ℝ
  td : ℝ
  zero_lt_tb : 0 < tb
  tb_lt_tc : tb < tc
  tc_lt_td : tc < td
  td_lt_one : td < 1

namespace JordanQuadrilateral

def a (Q : JordanQuadrilateral) : ℂ := Q.boundary 0

def b (Q : JordanQuadrilateral) : ℂ := Q.boundary Q.tb

def c (Q : JordanQuadrilateral) : ℂ := Q.boundary Q.tc

def d (Q : JordanQuadrilateral) : ℂ := Q.boundary Q.td

def arcAB (Q : JordanQuadrilateral) : Set ℂ := Q.boundary '' Icc 0 Q.tb

def arcCD (Q : JordanQuadrilateral) : Set ℂ := Q.boundary '' Icc Q.tc Q.td

end JordanQuadrilateral

def upperHalfPlane : Set ℂ := {z | 0 < z.im}

def IsConformalParameter (Q : JordanQuadrilateral) (x : ℝ) : Prop :=
  x ∈ Ioo 0 1 ∧ ∃ f g : ℂ → ℂ,
    DifferentiableOn ℂ f Q.domain ∧
    DifferentiableOn ℂ g upperHalfPlane ∧
    MapsTo f Q.domain upperHalfPlane ∧
    MapsTo g upperHalfPlane Q.domain ∧
    (∀ z ∈ Q.domain, g (f z) = z) ∧
    (∀ w ∈ upperHalfPlane, f (g w) = w) ∧
    Tendsto f (𝓝[Q.domain] Q.a) (𝓝 0) ∧
    Tendsto f (𝓝[Q.domain] Q.b) (𝓝 (x : ℂ)) ∧
    Tendsto f (𝓝[Q.domain] Q.c) (𝓝 1) ∧
    Tendsto (fun z => ‖f z‖) (𝓝[Q.domain] Q.d) atTop

def cardyWeight (u : ℝ) : ℝ := (u * (1 - u)) ^ (-(2 : ℝ) / 3)

def cardyIntegral (x : ℝ) : ℝ :=
  (∫ u in 0..x, cardyWeight u) / (∫ u in 0..1, cardyWeight u)

namespace JordanQuadrilateral

lemma boundary_ne_of_lt (Q : JordanQuadrilateral) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (ht : t < 1) : Q.boundary s ≠ Q.boundary t := by
  intro heq
  exact hst.ne (Q.boundary_injective ⟨hs, hst.trans ht⟩ ⟨hs.trans hst.le, ht⟩ heq)

theorem marks_distinct (Q : JordanQuadrilateral) :
    Q.a ≠ Q.b ∧ Q.a ≠ Q.c ∧ Q.a ≠ Q.d ∧ Q.b ≠ Q.c ∧ Q.b ≠ Q.d ∧ Q.c ≠ Q.d := by
  have h0b := Q.zero_lt_tb
  have hbc := Q.tb_lt_tc
  have hcd := Q.tc_lt_td
  have hd1 := Q.td_lt_one
  exact ⟨Q.boundary_ne_of_lt le_rfl h0b (by linarith),
    Q.boundary_ne_of_lt le_rfl (by linarith) (by linarith),
    Q.boundary_ne_of_lt le_rfl (by linarith) hd1,
    Q.boundary_ne_of_lt h0b.le hbc (by linarith),
    Q.boundary_ne_of_lt h0b.le (by linarith) hd1,
    Q.boundary_ne_of_lt (by linarith) hcd hd1⟩

theorem arcAB_subset_frontier (Q : JordanQuadrilateral) : Q.arcAB ⊆ frontier Q.domain := by
  rw [← Q.boundary_image]
  apply image_mono
  exact Icc_subset_Icc le_rfl (Q.tb_lt_tc.trans (Q.tc_lt_td.trans Q.td_lt_one)).le

theorem arcCD_subset_frontier (Q : JordanQuadrilateral) : Q.arcCD ⊆ frontier Q.domain := by
  rw [← Q.boundary_image]
  apply image_mono
  exact Icc_subset_Icc (Q.zero_lt_tb.trans Q.tb_lt_tc).le Q.td_lt_one.le

theorem endpoints_mem_arcs (Q : JordanQuadrilateral) :
    Q.a ∈ Q.arcAB ∧ Q.b ∈ Q.arcAB ∧ Q.c ∈ Q.arcCD ∧ Q.d ∈ Q.arcCD := by
  exact ⟨mem_image_of_mem _ ⟨le_rfl, Q.zero_lt_tb.le⟩,
    mem_image_of_mem _ ⟨Q.zero_lt_tb.le, le_rfl⟩,
    mem_image_of_mem _ ⟨le_rfl, Q.tc_lt_td.le⟩,
    mem_image_of_mem _ ⟨Q.tc_lt_td.le, le_rfl⟩⟩

end JordanQuadrilateral

lemma cardyWeight_complex {u : ℝ} (hu : u ∈ Icc 0 1) :
    (cardyWeight u : ℂ) =
      (u : ℂ) ^ ((1 / 3 : ℂ) - 1) * (1 - (u : ℂ)) ^ ((1 / 3 : ℂ) - 1) := by
  have h₁ : (1 / 3 : ℂ) - 1 = ((-(2 : ℝ) / 3 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [cardyWeight, Real.mul_rpow hu.1 (sub_nonneg.mpr hu.2),
    Complex.ofReal_mul, Complex.ofReal_cpow hu.1,
    Complex.ofReal_cpow (sub_nonneg.mpr hu.2), h₁]
  push_cast
  rfl

theorem cardyDenominator_eq_beta :
    ((∫ u in 0..1, cardyWeight u : ℝ) : ℂ) =
      Complex.betaIntegral (1 / 3) (1 / 3) := by
  rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro u hu
  exact cardyWeight_complex (by simpa only [uIcc_of_le zero_le_one] using hu)

theorem cardyDenominator_eq_gamma :
    (∫ u in 0..1, cardyWeight u) =
      Real.Gamma (1 / 3) ^ 2 / Real.Gamma (2 / 3) := by
  apply Complex.ofReal_injective
  rw [cardyDenominator_eq_beta,
    Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num)]
  have h : (1 / 3 : ℂ) + 1 / 3 = 2 / 3 := by norm_num
  rw [h]
  rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num,
    show (2 / 3 : ℂ) = ((2 / 3 : ℝ) : ℂ) by norm_num,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal]
  push_cast
  ring

theorem cardyDenominator_pos : 0 < ∫ u in 0..1, cardyWeight u := by
  rw [cardyDenominator_eq_gamma]
  exact div_pos (pow_pos (Real.Gamma_pos_of_pos (by norm_num)) _)
    (Real.Gamma_pos_of_pos (by norm_num))

@[simp] theorem cardyIntegral_zero : cardyIntegral 0 = 0 := by
  simp [cardyIntegral]

@[simp] theorem cardyIntegral_one : cardyIntegral 1 = 1 := by
  exact div_self (ne_of_gt cardyDenominator_pos)

theorem cardyWeight_integrable : IntervalIntegrable cardyWeight volume 0 1 := by
  have h := Complex.betaIntegral_convergent
    (u := (1 / 3 : ℂ)) (v := (1 / 3 : ℂ)) (by norm_num) (by norm_num)
  have h' : IntervalIntegrable (fun u : ℝ =>
      ((u : ℂ) ^ ((1 / 3 : ℂ) - 1) *
        (1 - (u : ℂ)) ^ ((1 / 3 : ℂ) - 1)).re) volume 0 1 := ⟨h.1.re, h.2.re⟩
  refine IntervalIntegrable.congr ?_ h'
  intro u hu
  have hu' : u ∈ Icc (0 : ℝ) 1 := by
    exact Ioc_subset_Icc_self (by simpa only [uIoc_of_le zero_le_one] using hu)
  simpa only [Complex.ofReal_re] using congrArg Complex.re (cardyWeight_complex hu').symm

theorem cardyWeight_integrable_subinterval {s t : ℝ} (hs : 0 ≤ s)
    (ht : t ≤ 1) (hst : s ≤ t) : IntervalIntegrable cardyWeight volume s t := by
  apply cardyWeight_integrable.mono_set
  rw [uIcc_of_le hst, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc hs ht

theorem cardyWeight_nonneg {u : ℝ} (hu : u ∈ Icc 0 1) : 0 ≤ cardyWeight u := by
  exact Real.rpow_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) _

theorem cardyWeight_pos {u : ℝ} (hu : u ∈ Ioo 0 1) : 0 < cardyWeight u := by
  exact Real.rpow_pos_of_pos (mul_pos hu.1 (sub_pos.mpr hu.2)) _

lemma cardyWeight_symm (u : ℝ) : cardyWeight (1 - u) = cardyWeight u := by
  unfold cardyWeight
  congr 1
  ring

theorem cardyIntegral_continuousOn : ContinuousOn cardyIntegral (Icc 0 1) := by
  have h := intervalIntegral.continuousOn_primitive_interval
    ((intervalIntegrable_iff' (by finiteness)).mp cardyWeight_integrable)
  rw [uIcc_of_le zero_le_one] at h
  exact h.div_const _

theorem cardyIntegral_strictMonoOn : StrictMonoOn cardyIntegral (Icc 0 1) := by
  intro a ha b hb hab
  have h0a := cardyWeight_integrable_subinterval (s := 0) le_rfl ha.2 ha.1
  have habi := cardyWeight_integrable_subinterval ha.1 hb.2 hab.le
  have hp : 0 < ∫ u in a..b, cardyWeight u := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on habi _ hab
    intro u hu
    exact cardyWeight_pos ⟨ha.1.trans_lt hu.1, hu.2.trans_le hb.2⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals h0a habi
  apply (div_lt_div_iff_of_pos_right cardyDenominator_pos).mpr
  linarith

theorem cardyIntegral_mem_Icc {x : ℝ} (hx : x ∈ Icc 0 1) :
    cardyIntegral x ∈ Icc 0 1 := by
  have h := cardyIntegral_strictMonoOn.monotoneOn
  constructor
  · simpa using h (show (0 : ℝ) ∈ Icc 0 1 by simp) hx hx.1
  · simpa using h hx (show (1 : ℝ) ∈ Icc 0 1 by simp) hx.2

theorem cardyIntegral_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 1) :
    cardyIntegral x ∈ Ioo 0 1 := by
  constructor
  · simpa using cardyIntegral_strictMonoOn (show (0 : ℝ) ∈ Icc 0 1 by simp)
      ⟨hx.1.le, hx.2.le⟩ hx.1
  · simpa using cardyIntegral_strictMonoOn ⟨hx.1.le, hx.2.le⟩
      (show (1 : ℝ) ∈ Icc 0 1 by simp) hx.2

theorem cardyIntegral_reflection {x : ℝ} (hx : x ∈ Icc 0 1) :
    cardyIntegral (1 - x) = 1 - cardyIntegral x := by
  have hx' : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h0 := cardyWeight_integrable_subinterval (s := 0) le_rfl hx'.2 hx'.1
  have h1 := cardyWeight_integrable_subinterval hx'.1 le_rfl hx'.2
  have hsub : (∫ u in 0..x, cardyWeight u) = ∫ u in (1 - x)..1, cardyWeight u := by
    simpa only [cardyWeight_symm, sub_zero] using
      intervalIntegral.integral_comp_sub_left (a := 0) (b := x) cardyWeight 1
  apply (eq_sub_iff_add_eq).mpr
  unfold cardyIntegral
  rw [← add_div, hsub, intervalIntegral.integral_add_adjacent_intervals h0 h1]
  exact div_self (ne_of_gt cardyDenominator_pos)

@[simp] theorem cardyIntegral_half : cardyIntegral (1 / 2) = 1 / 2 := by
  have h := cardyIntegral_reflection (x := 1 / 2) (by norm_num)
  norm_num only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

end Cardy

end

end OAI
