-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs

@[expose] public section

/-!
# Circle meshes and the probability estimate of Lemma 3.1

The geometric path reductions are explicit hypotheses. The probability
estimates use arbitrary events under a finite measure.

Version 1.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory PercolationRSW
open scoped Classical ENNReal

namespace FixedChart
noncomputable section
namespace Collar

/-! ## A finite Euclidean circle mesh -/

/-- The unit vector of angle `t`. -/
def direction (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.I)

theorem norm_direction (t : ℝ) : ‖direction t‖ = 1 := by
  rw [direction, Complex.norm_exp_ofReal_mul_I]

theorem direction_mul (s t : ℝ) :
    direction s * direction t = direction (s + t) := by
  unfold direction
  rw [← Complex.exp_add, Complex.ofReal_add, add_mul]

/-- The chord length is at most the angular distance on the real line. -/
theorem direction_sub_le (s t : ℝ) :
    ‖direction s - direction t‖ ≤ |s - t| := by
  let m := (s + t) / 2
  let u := (s - t) / 2
  have h₁ : m + u = s := by
    dsimp [m, u]
    ring
  have h₂ : m + -u = t := by
    dsimp [m, u]
    ring
  have hfactor : direction s - direction t =
      direction m * (direction u - direction (-u)) := by
    rw [mul_sub, direction_mul, direction_mul, h₁, h₂]
  have hsin : direction u - direction (-u) =
      ((2 * Real.sin u : ℝ) : ℂ) * Complex.I := by
    rw [two_mul]
    simp only [direction, Complex.exp_mul_I, Complex.ofReal_neg,
      Complex.cos_neg, Complex.sin_neg, Complex.ofReal_add, Complex.ofReal_sin]
    ring
  have hu : |u| = |s - t| / 2 := by
    dsimp [u]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hfactor, norm_mul, norm_direction, one_mul, hsin, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [hu, (Real.abs_sin_le_abs : |Real.sin u| ≤ |u|)]

/-- Mesh angles start at `-π` and advance in steps of `δ`.
A negative radius gives the empty mesh. -/
def mesh (x : ℂ) (r δ : ℝ) : Finset ℂ :=
  if 0 ≤ r then
    (Finset.range (⌊2 * Real.pi / δ⌋₊ + 1)).image
      (fun k : ℕ => x + (r : ℂ) * direction ((k : ℝ) * δ - Real.pi))
  else ∅

theorem mesh_on_circle {x y : ℂ} {r δ : ℝ} (hy : y ∈ mesh x r δ) :
    ‖y - x‖ = r := by
  by_cases hr : 0 ≤ r
  · rw [mesh, ite_eq_left hr] at hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    rw [add_sub_cancel_left, norm_mul, norm_direction, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  · simp [mesh, hr] at hy

theorem mesh_card (x : ℂ) (r : ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ((mesh x r δ).card : ℝ) ≤ 10 / δ := by
  by_cases hr : 0 ≤ r
  · rw [mesh, ite_eq_left hr]
    refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
    rw [Finset.card_range, Nat.cast_add, Nat.cast_one]
    have hf : (⌊2 * Real.pi / δ⌋₊ : ℝ) ≤ 2 * Real.pi / δ :=
      Nat.floor_le (by positivity)
    refine (add_le_add hf le_rfl).trans ?_
    rw [le_div_iff₀ hδ, add_mul, div_mul_cancel₀ _ hδ.ne', one_mul]
    linarith only [Real.pi_lt_four, hδ₁]
  · rw [mesh, ite_eq_right hr, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Round the shifted principal argument down to a mesh angle. -/
private theorem angle_approx (z : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k ∈ Finset.range (⌊2 * Real.pi / δ⌋₊ + 1),
      ‖direction z.arg - direction ((k : ℝ) * δ - Real.pi)‖ ≤ δ := by
  let k := ⌊(z.arg + Real.pi) / δ⌋₊
  have hlo : 0 ≤ z.arg + Real.pi := by
    linarith only [Complex.neg_pi_lt_arg z]
  have hhi : z.arg + Real.pi ≤ 2 * Real.pi := by
    linarith only [Complex.arg_le_pi z]
  have hk : (k : ℝ) ≤ (z.arg + Real.pi) / δ :=
    Nat.floor_le (div_nonneg hlo hδ.le)
  have hk' : (z.arg + Real.pi) / δ < (k : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hindex : k ≤ ⌊2 * Real.pi / δ⌋₊ :=
    Nat.le_floor (hk.trans (div_le_div_of_nonneg_right hhi hδ.le))
  refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hindex), ?_⟩
  refine (direction_sub_le _ _).trans ?_
  have ha := (le_div_iff₀ hδ).mp hk
  have hb := (div_lt_iff₀ hδ).mp hk'
  exact abs_le.mpr ⟨by linarith only [ha, hδ], by linarith only [hb]⟩

/-- The radial error is at most `5d`. The angular error contributes at
most `(R + 3d)δ`. -/
theorem mesh_covers {x a : ℂ} {R d δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hd : d < δ * R / 100)
    (ha : R - 2 * d ≤ ‖a - x‖) (ha' : ‖a - x‖ ≤ R + 2 * d) :
    ∃ y ∈ mesh x (R + 3 * d) δ, ‖a - y‖ < 2 * δ * R := by
  let r := R + 3 * d
  have hd₀ : 0 ≤ d := by linarith only [ha, ha']
  have hr : 0 ≤ r := by
    dsimp [r]
    linarith only [ha', hd₀, norm_nonneg (a - x)]
  have hrad : |‖a - x‖ - r| ≤ 5 * d := by
    dsimp [r]
    exact abs_le.mpr
      ⟨by linarith only [ha], by linarith only [ha', hd₀]⟩
  obtain ⟨k, hk, hangle⟩ := angle_approx (a - x) hδ
  let t := (k : ℝ) * δ - Real.pi
  have hpolar : (‖a - x‖ : ℂ) * direction (a - x).arg = a - x := by
    rw [direction, Complex.norm_mul_exp_arg_mul_I]
  have hsplit : a - (x + (r : ℂ) * direction t) =
      ((‖a - x‖ - r : ℝ) : ℂ) * direction (a - x).arg +
        (r : ℂ) * (direction (a - x).arg - direction t) := by
    rw [Complex.ofReal_sub, sub_mul, hpolar]
    ring
  change ∃ y ∈ mesh x r δ, ‖a - y‖ < 2 * δ * R
  refine ⟨x + (r : ℂ) * direction t, ?_, ?_⟩
  · rw [mesh, ite_eq_left hr]
    exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
  · rw [hsplit]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    simp only [norm_mul, norm_direction, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr]
    refine lt_of_le_of_lt
      (add_le_add hrad (mul_le_mul_of_nonneg_left hangle hr)) ?_
    dsimp [r]
    linarith only [hd, hd₀, mul_le_mul_of_nonneg_left hδ₁.le hd₀]

/-- A finite net for the whole boundary strip of Lemma 3.1. -/
theorem circle_net (x : ℂ) {R d δ : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ < 1) (hd : d < δ * R / 100) :
    ∃ s : Finset ℂ, (s.card : ℝ) ≤ 10 / δ ∧
      (∀ y ∈ s, ‖y - x‖ = R + 3 * d) ∧
      ∀ a : ℂ, R - 2 * d ≤ ‖a - x‖ → ‖a - x‖ ≤ R + 2 * d →
        ∃ y ∈ s, ‖a - y‖ ≤ 2 * δ * R := by
  refine ⟨mesh x (R + 3 * d) δ, mesh_card _ _ hδ hδ₁,
    fun _ hy => mesh_on_circle hy, ?_⟩
  intro a ha ha'
  obtain ⟨y, hy, hay⟩ := mesh_covers hδ hδ₁ hd ha ha'
  exact ⟨y, hy, hay.le⟩

/-! ## The union bounds at the two scales -/

/-- The path-to-half-plane implication supplied by the geometric argument.
The boundary witness may depend on the configuration. -/
def Witnessed {Ω : Type*} (x : ℂ) (R d ε : ℝ)
    (E : Set Ω) (A : ℂ → Set Ω) : Prop :=
  ∀ ω ∈ E, ∃ a : ℂ,
    R - 2 * d ≤ ‖a - x‖ ∧ ‖a - x‖ ≤ R + 2 * d ∧
    ∀ y ∈ mesh x (R + 3 * d) ε, ‖a - y‖ < 2 * ε * R → ω ∈ A y

theorem Witnessed.subset_union {Ω : Type*} {x : ℂ} {R d ε : ℝ}
    {E : Set Ω} {A : ℂ → Set Ω}
    (hw : Witnessed x R d ε E A)
    (hε : 0 < ε) (hε₁ : ε < 1) (hd : d < ε * R / 100) :
    E ⊆ ⋃ y ∈ mesh x (R + 3 * d) ε, A y := by
  intro ω hω
  obtain ⟨a, ha, ha', hw'⟩ := hw ω hω
  obtain ⟨y, hy, hay⟩ := mesh_covers hε hε₁ hd ha ha'
  exact Set.mem_iUnion₂.mpr ⟨y, hy, hw' y hy hay⟩

section Probability

variable {Ω : Type*} [MeasurableSpace Ω]
variable (μ : Measure Ω) [IsFiniteMeasure μ]

/-- A one-scale estimate using the actual mesh. -/
theorem mesh_union_bound {x : ℂ} {R d ε p : ℝ}
    {E : Set Ω} {A : ℂ → Set Ω}
    (hε : 0 < ε) (hε₁ : ε < 1) (hd : d < ε * R / 100)
    (hw : Witnessed x R d ε E A)
    (hA : ∀ y ∈ mesh x (R + 3 * d) ε, μ.real (A y) ≤ p)
    (hp : 0 ≤ p) :
    μ.real E ≤ (10 / ε) * p := by
  let s := mesh x (R + 3 * d) ε
  calc
    μ.real E ≤ μ.real (⋃ y ∈ s, A y) :=
      measureReal_mono (hw.subset_union hε hε₁ hd) (measure_ne_top μ _)
    _ ≤ ∑ y ∈ s, μ.real (A y) :=
      measureReal_biUnion_finset_le s A
    _ ≤ ∑ _y ∈ s, p := Finset.sum_le_sum hA
    _ = (s.card : ℝ) * p := by simp
    _ ≤ (10 / ε) * p :=
      mul_le_mul_of_nonneg_right (mesh_card x (R + 3 * d) hε hε₁) hp

/-- The separate contributions are `10 * 28²` and `10 * 112²`.
The weaker scale restrictions here suffice for the probability calculation. -/
theorem two_scale_bound {x : ℂ} {R d δ h C : ℝ}
    {E F : Set Ω} {A B : ℂ → Set Ω}
    (hδ : 0 < δ) (hδh : δ ≤ h) (hh : h < 1)
    (hd : d < δ * R / 100) (hC : 0 ≤ C)
    (hE : Witnessed x R d δ E A)
    (hF : Witnessed x R d h F B)
    (hA : ∀ y ∈ mesh x (R + 3 * d) δ,
      μ.real (A y) ≤ C * (14 * δ * R / (h * R / 2)) ^ 2)
    (hB : ∀ y ∈ mesh x (R + 3 * d) h,
      μ.real (B y) ≤ C * (14 * h * R / (R / 8)) ^ 2) :
    μ.real (E ∪ F) ≤
      7840 * C * (δ / h ^ 2) + 125440 * C * h := by
  have hh₀ : 0 < h := hδ.trans_le hδh
  have hδ₁ : δ < 1 := hδh.trans_lt hh
  rcases (E ∪ F).eq_empty_or_nonempty with hempty | ⟨ω, hω⟩
  · rw [hempty, Measure.real, measure_empty, ENNReal.toReal_zero]
    positivity
  have hd₀ : 0 ≤ d := by
    rcases hω with hω | hω
    · obtain ⟨a, ha, ha', _⟩ := hE ω hω
      linarith only [ha, ha']
    · obtain ⟨a, ha, ha', _⟩ := hF ω hω
      linarith only [ha, ha']
  have hR : 0 < R := by
    by_contra! hn
    linarith only [hd, hd₀, mul_nonpos_of_nonneg_of_nonpos hδ.le hn]
  have hd' : d < h * R / 100 := by
    linarith only [hd, mul_le_mul_of_nonneg_right hδh hR.le]
  calc
    μ.real (E ∪ F) ≤ μ.real E + μ.real F :=
      measureReal_union_le (μ := μ) (s₁ := E) (s₂ := F)
    _ ≤ (10 / δ) * (C * (14 * δ * R / (h * R / 2)) ^ 2) +
        (10 / h) * (C * (14 * h * R / (R / 8)) ^ 2) :=
      add_le_add
        (mesh_union_bound μ hδ hδ₁ hd hE hA (by positivity))
        (mesh_union_bound μ hh₀ hh hd' hF hB (by positivity))
    _ = 7840 * C * (δ / h ^ 2) + 125440 * C * h := by
      field_simp [hδ.ne', hh₀.ne', hR.ne'] <;> ring

/-- The probability conclusion of Lemma 3.1 with explicit constant
`125440 * C`. The arguments of `H` are the inner radius, outer radius
and tangent point. -/
theorem collar_probability {x : ℂ} {R d δ h C : ℝ}
    {E F : Set Ω} (H : ℝ → ℝ → ℂ → Set Ω)
    (hh : h < 1 / 1000) (hδ : 0 < δ) (hδh : δ < h / 200)
    (hd : d < δ * R / 100) (hC : 0 ≤ C)
    (hE : Witnessed x R d δ E (H (14 * δ * R) (h * R / 2)))
    (hF : Witnessed x R d h F (H (14 * h * R) (R / 8)))
    (hA : ∀ y ∈ mesh x (R + 3 * d) δ,
      μ.real (H (14 * δ * R) (h * R / 2) y) ≤
        C * (14 * δ * R / (h * R / 2)) ^ 2)
    (hB : ∀ y ∈ mesh x (R + 3 * d) h,
      μ.real (H (14 * h * R) (R / 8) y) ≤
        C * (14 * h * R / (R / 8)) ^ 2) :
    μ.real (E ∪ F) ≤ (125440 * C) * (δ / h ^ 2 + h) := by
  have hle : δ ≤ h := by linarith only [hδ, hδh]
  have hh₁ : h < 1 := by linarith only [hh]
  refine (two_scale_bound μ hδ hle hh₁ hd hC hE hF hA hB).trans ?_
  have hn : 0 ≤ C * (δ / h ^ 2) := by positivity
  linarith only [hn]

end Probability

/-! ## Fresh endpoint colors and the eight ordered words -/

/-- Independent fair colors on all new cut points. -/
def freshColors (ι : Type*) : Measure (ι → Bool) :=
  Measure.infinitePi (fun _ : ι =>
    bernoulliMeasure true false PeriodicTriangulation.halfParam)

instance (ι : Type*) : IsProbabilityMeasure (freshColors ι) := by
  unfold freshColors
  infer_instance

/-- Any prescribed colors on six distinct endpoints have probability
`2⁻⁶`, regardless of how many other cut points were added. -/
theorem six_endpoint_probability {ι : Type*}
    (S : Finset ι) (hS : S.card = 6) (c : S → Bool) :
    (freshColors ι).real {η | ∀ v : S, η v.val = c v} = 1 / 64 := by
  let coin : Measure Bool :=
    bernoulliMeasure true false PeriodicTriangulation.halfParam
  have hmap : Measure.map S.restrict (freshColors ι) =
      Measure.pi (fun _ : S => coin) :=
    Measure.infinitePi_map_restrict (μ := fun _ : ι => coin)
  have hpre : {η : ι → Bool | ∀ v : S, η v.val = c v} =
      S.restrict ⁻¹' ({c} : Set (S → Bool)) := by
    ext η
    change (∀ v : S, η v.val = c v) ↔ S.restrict η = c
    exact ⟨fun h => funext h, fun h v => congrFun h v⟩
  have hpi : ({c} : Set (S → Bool)) =
      Set.univ.pi (fun v => ({c v} : Set Bool)) := by
    ext g
    constructor
    · intro h v _
      exact congrFun (show g = c from h) v
    · intro h
      exact funext fun v => h v trivial
  have hw (b : Bool) : coin {b} = ENNReal.ofReal (1 / 2) := by
    unfold coin
    rw [bernoulliMeasure_singleton_bool]
    cases b <;> norm_num [bitWeight, PeriodicTriangulation.halfParam]
  rw [Measure.real, hpre,
    ← Measure.map_apply (Finset.measurable_restrict S) (MeasurableSet.singleton c),
    hmap, hpi, Measure.pi_pi]
  simp_rw [hw]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hS,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- The six endpoints and their prescribed colors may be chosen after
seeing the original configuration, before sampling the fresh colors. -/
def MatchedBy {Ω ι : Type*} (E : Set Ω)
    (A : (Fin 3 → Bool) → Set (Ω × (ι → Bool))) : Prop :=
  ∀ ω ∈ E, ∃ (S : Finset ι) (c : S → Bool), S.card = 6 ∧
    ∀ η : ι → Bool, (∀ v : S, η v.val = c v) →
      ∃ w : Fin 3 → Bool, (ω, η) ∈ A w

/- Integrate the lower bound on the probability of a section.
A measurable envelope of the augmented event permits arbitrary events
and avoids a measurability requirement on the choice of endpoints. -/
open MeasureTheory.Measure in
private theorem section_bound {Ω Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (ν : Measure Y) [IsFiniteMeasure ν]
    (E : Set Ω) (U : Set (Ω × Y))
    (h : ∀ ω ∈ E, 1 / 64 ≤ ν.real (Prod.mk ω ⁻¹' U)) :
    μ.real E ≤ 64 * (μ.prod ν).real U := by
  let B := toMeasurable (μ.prod ν) U
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  let f : Ω → ℝ≥0∞ := fun ω => ν (Prod.mk ω ⁻¹' B)
  let q := ENNReal.ofReal (1 / 64)
  have hf : Measurable f := by
    unfold f
    apply measurable_measure_prodMk_left
    exact hB
  let D : Set Ω := {ω | q ≤ f ω}
  have hD : MeasurableSet D := measurableSet_le measurable_const hf
  have hED : E ⊆ D := by
    intro ω hω
    have hsub : Prod.mk ω ⁻¹' U ⊆ Prod.mk ω ⁻¹' B :=
      fun _ hy => subset_toMeasurable (μ.prod ν) U hy
    have ht : 1 / 64 ≤ ν.real (Prod.mk ω ⁻¹' B) :=
      (h ω hω).trans (measureReal_mono hsub)
    have he := ENNReal.ofReal_le_ofReal ht
    rw [Measure.real, ENNReal.ofReal_toReal
      (measure_ne_top ν (Prod.mk ω ⁻¹' B))] at he
    exact he
  have hi : q * μ E ≤ (μ.prod ν) U := by
    calc
      q * μ E ≤ q * μ D :=
        mul_le_mul_of_nonneg_left (measure_mono hED) (by positivity)
      _ = ∫⁻ ω, D.indicator (fun _ => q) ω ∂μ := by
        rw [lintegral_indicator hD, lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ ω, f ω ∂μ := by
        apply lintegral_mono
        intro ω
        by_cases hω : ω ∈ D
        · rw [Set.indicator_of_mem hω]
          exact hω
        · rw [Set.indicator_of_notMem hω]
          exact bot_le
      _ = (μ.prod ν) B := (Measure.prod_apply hB).symm
      _ = (μ.prod ν) U := measure_toMeasurable U
  have hreal := ENNReal.toReal_mono (measure_ne_top (μ.prod ν) U) hi
  have hq : q.toReal = 1 / 64 := ENNReal.toReal_ofReal (by norm_num)
  rw [ENNReal.toReal_mul, hq] at hreal
  unfold Measure.real
  linarith only [hreal]

/-- Matching the six endpoints costs a factor of `64`, followed by a
union bound over the ordered words. -/
theorem matching_bound {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {E : Set Ω} {A : (Fin 3 → Bool) → Set (Ω × (ι → Bool))}
    (hm : MatchedBy E A) :
    μ.real E ≤ 64 * ∑ w : Fin 3 → Bool,
      (μ.prod (freshColors ι)).real (A w) := by
  let U := ⋃ w ∈ (Finset.univ : Finset (Fin 3 → Bool)), A w
  have hs : ∀ ω ∈ E, 1 / 64 ≤
      (freshColors ι).real (Prod.mk ω ⁻¹' U) := by
    intro ω hω
    obtain ⟨S, c, hS, hc⟩ := hm ω hω
    rw [← six_endpoint_probability S hS c]
    refine measureReal_mono ?_ (measure_ne_top (freshColors ι) _)
    intro η hη
    obtain ⟨w, hw⟩ := hc η hη
    change (ω, η) ∈ ⋃ w ∈ (Finset.univ : Finset (Fin 3 → Bool)), A w
    exact Set.mem_iUnion₂.mpr ⟨w, Finset.mem_univ _, hw⟩
  have hu : (μ.prod (freshColors ι)).real U ≤
      ∑ w : Fin 3 → Bool, (μ.prod (freshColors ι)).real (A w) :=
    measureReal_biUnion_finset_le Finset.univ A
  exact (section_bound μ (freshColors ι) E U hs).trans
    (mul_le_mul_of_nonneg_left hu (by norm_num))

/-- Numerical reduction using the ordered-color equality of I, Lemma 2.21,
on the cut rectangle and a bound for the alternating word. -/
theorem color_reduction {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {E : Set Ω} {A : (Fin 3 → Bool) → Set (Ω × (ι → Bool))} {p : ℝ}
    (hm : MatchedBy E A)
    (heq : ∀ w, (μ.prod (freshColors ι)).real (A w) =
      (μ.prod (freshColors ι)).real (A word3BWB))
    (halt : (μ.prod (freshColors ι)).real (A word3BWB) ≤ p) :
    μ.real E ≤ 512 * p := by
  refine (matching_bound μ hm).trans ?_
  calc
    _ ≤ 64 * ∑ _ : Fin 3 → Bool, p :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun w _ => (heq w).le.trans halt) (by norm_num)
    _ = 512 * p := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
      norm_num <;> ring

end Collar
end
end FixedChart
