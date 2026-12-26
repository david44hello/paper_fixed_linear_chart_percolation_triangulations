-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import FixedChart.Defs
public import CriticalCharts.Measurable

@[expose] public section

/-! # Absolute finiteness of the stationary closed-sum intensities
Version 1. The finiteness input from I, Proposition 2.15, concerns
only the nonnegative stationary energy at unit mesh. -/

set_option autoImplicit false

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Classical ComplexConjugate

namespace FixedChart
noncomputable section

variable (T : PeriodicTriangulation)

/-- The deterministic microscopic densities are finite sums over the
fixed fundamental face representatives. -/
theorem finite_stationary_data :
    0 < T.fundArea ∧
    T.Ap = (3 / (4 * T.fundArea)) *
      ∑ t ∈ T.fundFaces, ‖pCoeff (T.triPos t)‖ ^ 2 ∧
    T.Aq = (3 / (4 * T.fundArea)) *
      ∑ t ∈ T.fundFaces, ‖qCoeff (T.triPos t)‖ ^ 2 ∧
    T.Apq = ((3 / (4 * T.fundArea) : ℝ) : ℂ) *
      ∑ t ∈ T.fundFaces, pCoeff (T.triPos t) * qCoeff (T.triPos t) ∧
    T.Ap - T.Aq = Real.sqrt 3 :=
  ⟨T.fundArea_pos, rfl, rfl, rfl, T.Ap_sub_Aq⟩

/-- The constant-weight field of each label is a finite sum over its
tagged faces, including the case of an isolated open edge. -/
theorem stationary_Q_eq_sum (ω : T.V → Bool) (l : T.Label) :
    T.QfieldInf (fun _ => 1) ω l =
      ∑ t ∈ faces T l, qCoeff (T.triPos t) * conj (T.Zval ω l t) := by
  simp only [PeriodicTriangulation.QfieldInf, one_mul]
  refine tsum_eq_sum fun t ht => ?_
  have hz : T.Zval ω l t = 0 := by
    by_contra hn
    exact ht (BulkTransport.Dual.active_of_Z hn).2
  rw [hz, map_zero, mul_zero]

/-- The summand in the definition of `theta`. -/
def cellEnergy (ω : T.V → Bool) (l : T.Label) : ℝ :=
  if inCell T ω l then ‖T.QfieldInf (fun _ => 1) ω l‖ ^ 2 else 0

/-- The summand in the definition of `theta₂`. -/
def cellSquare (ω : T.V → Bool) (l : T.Label) : ℂ :=
  if inCell T ω l then (T.QfieldInf (fun _ => 1) ω l) ^ 2 else 0

theorem norm_cellSquare (ω : T.V → Bool) (l : T.Label) :
    ‖cellSquare T ω l‖ = cellEnergy T ω l := by
  by_cases h : inCell T ω l
  · simp only [cellSquare, cellEnergy, ite_eq_left h, norm_pow]
  · simp only [cellSquare, cellEnergy, ite_eq_right h, norm_zero]

theorem cellEnergy_nonneg (ω : T.V → Bool) (l : T.Label) :
    0 ≤ cellEnergy T ω l := by
  rw [← norm_cellSquare]
  exact norm_nonneg _

theorem norm_cellEnergy (ω : T.V → Bool) (l : T.Label) :
    ‖cellEnergy T ω l‖ = cellEnergy T ω l := by
  rw [Real.norm_eq_abs, abs_of_nonneg (cellEnergy_nonneg T ω l)]

/-- Finiteness input from I, Proposition 2.15, at zero shift and zero
diameter cutoff. Each summand is nonnegative, so the summability is
absolute. Integrability is required for the actual stationary sum. -/
def StationaryFinite : Prop :=
  (∀ᵐ ω ∂T.critMeasure, Summable (cellEnergy T ω)) ∧
  Integrable (fun ω => ∑' l, cellEnergy T ω l) T.critMeasure

/-- The geometric part of cell membership is deterministic for a fixed
label. Whenever membership is possible, its event is the active event. -/
theorem inCell_measurable (l : T.Label) :
    MeasurableSet {ω | inCell T ω l} := by
  by_cases h : ∃ ξ, inCell T ξ l
  · obtain ⟨ξ, hξ⟩ := h
    have he : {ω | inCell T ω l} = {ω | T.IsActiveLabel ω l} := by
      ext ω
      change inCell T ω l ↔ T.IsActiveLabel ω l
      exact ⟨fun hω => hω.1, fun ha => ⟨ha, hξ.2⟩⟩
    rw [he]
    exact active_measurable T l
  · push Not at h
    simp [h]

/-- A single countable set contains every potentially contributing label
simultaneously for all configurations. -/
theorem inCell_countable :
    {l : T.Label | ∃ ω, inCell T ω l}.Countable := by
  apply (active_countable T).mono
  rintro l ⟨ω, hω⟩
  exact ⟨ω, hω.1⟩

/-- Measurability of a stationary cell sum follows by restricting the
label index to its countable potential support. A fixed label's field
depends on the configuration only through its active event. -/
theorem cell_sum_measurable {E : Type} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [SecondCountableTopology E] (G : ℂ → E) :
    Measurable (fun ω => ∑' l : T.Label, if inCell T ω l then
      G (T.QfieldInf (fun _ => 1) ω l) else 0) := by
  let S := {l : T.Label | ∃ ω, inCell T ω l}
  have hS : S.Countable := inCell_countable T
  letI : Countable S := hS.to_subtype
  let f (ω : T.V → Bool) (l : T.Label) : E :=
    if inCell T ω l then G (T.QfieldInf (fun _ => 1) ω l) else 0
  have hm (l : T.Label) : Measurable (fun ω => f ω l) := by
    exact Measurable.ite (inCell_measurable T l)
      (atom_measurable T (fun _ => 1) l (fun _ q => G q)) measurable_const
  have he : (fun ω => ∑' l, f ω l) = fun ω => ∑' l : S, f ω l.val := by
    funext ω
    symm
    refine tsum_subtype_eq_of_support_subset (s := S) (f := f ω) ?_
    intro l hl
    by_contra hn
    have h : ¬ inCell T ω l := fun hω => hn ⟨ω, hω⟩
    exact hl (by simp only [f, ite_eq_right h])
  change Measurable (fun ω => ∑' l, f ω l)
  rw [he]
  exact Measurable.tsum fun l : S => hm l.val

theorem cellEnergy_sum_measurable :
    Measurable (fun ω => ∑' l, cellEnergy T ω l) :=
  cell_sum_measurable T (fun q => ‖q‖ ^ 2)

theorem cellSquare_sum_measurable :
    Measurable (fun ω => ∑' l, cellSquare T ω l) :=
  cell_sum_measurable T (fun q => q ^ 2)

theorem theta_eq_cellEnergy :
    theta T = T.fundArea⁻¹ *
      ∫ ω, (∑' l, cellEnergy T ω l) ∂T.critMeasure :=
  rfl

theorem theta₂_eq_cellSquare :
    theta₂ T = ((T.fundArea⁻¹ : ℝ) : ℂ) *
      ∫ ω, (∑' l, cellSquare T ω l) ∂T.critMeasure :=
  rfl

variable {T}

/-- The real stationary energy gives absolute summability of the
complex stationary square term by term. -/
theorem StationaryFinite.square_absSummable (h : StationaryFinite T) :
    ∀ᵐ ω ∂T.critMeasure, Summable (fun l => ‖cellSquare T ω l‖) := by
  filter_upwards [h.1] with ω hω
  simpa only [norm_cellSquare] using hω

theorem StationaryFinite.square_summable (h : StationaryFinite T) :
    ∀ᵐ ω ∂T.critMeasure, Summable (cellSquare T ω) := by
  filter_upwards [h.square_absSummable] with ω hω
  exact hω.of_norm

/-- The sum of the absolute values is itself integrable. -/
theorem StationaryFinite.integrable_square_norms (h : StationaryFinite T) :
    Integrable (fun ω => ∑' l, ‖cellSquare T ω l‖) T.critMeasure := by
  simp only [norm_cellSquare]
  exact h.2

theorem StationaryFinite.square_bound (h : StationaryFinite T) :
    ∀ᵐ ω ∂T.critMeasure,
      ‖∑' l, cellSquare T ω l‖ ≤ ∑' l, cellEnergy T ω l := by
  filter_upwards [h.square_absSummable] with ω hω
  simpa only [norm_cellSquare] using norm_tsum_le_tsum_norm hω

/-- Measurability and domination by the nonnegative stationary sum
give Bochner integrability of the complex stationary sum. -/
theorem StationaryFinite.integrable_square (h : StationaryFinite T) :
    Integrable (fun ω => ∑' l, cellSquare T ω l) T.critMeasure := by
  exact h.2.mono' (cellSquare_sum_measurable T).aestronglyMeasurable
    h.square_bound

theorem norm_theta₂_le_theta (h : StationaryFinite T) :
    ‖theta₂ T‖ ≤ theta T := by
  have ha : 0 ≤ T.fundArea⁻¹ := (inv_pos.mpr T.fundArea_pos).le
  rw [theta₂_eq_cellSquare, theta_eq_cellEnergy, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
  refine mul_le_mul_of_nonneg_left ?_ ha
  refine (norm_integral_le_integral_norm _).trans ?_
  exact integral_mono_ae h.integrable_square.norm h.2 h.square_bound

/-- Both stationary intensities in the fixed-chart formula are
well-defined by absolutely summable label series and integrable
stationary sums. The same nonnegative energy controls the sum of
absolute values of the complex series and its normalized expectation. -/
theorem intensities_well_defined (h : StationaryFinite T) :
    (∀ᵐ ω ∂T.critMeasure,
      Summable (cellEnergy T ω) ∧
      Summable (fun l => ‖cellEnergy T ω l‖) ∧
      Summable (cellSquare T ω) ∧
      Summable (fun l => ‖cellSquare T ω l‖)) ∧
    Integrable (fun ω => ∑' l, cellEnergy T ω l) T.critMeasure ∧
    Integrable (fun ω => ∑' l, ‖cellEnergy T ω l‖) T.critMeasure ∧
    Integrable (fun ω => ∑' l, cellSquare T ω l) T.critMeasure ∧
    Integrable (fun ω => ∑' l, ‖cellSquare T ω l‖) T.critMeasure ∧
    theta T = T.fundArea⁻¹ *
      (∫ ω, (∑' l, cellEnergy T ω l) ∂T.critMeasure) ∧
    theta₂ T = ((T.fundArea⁻¹ : ℝ) : ℂ) *
      (∫ ω, (∑' l, cellSquare T ω l) ∂T.critMeasure) ∧
    0 ≤ theta T ∧ ‖theta₂ T‖ ≤ theta T := by
  have hb := norm_theta₂_le_theta h
  refine ⟨?_, h.2, ?_, h.integrable_square, h.integrable_square_norms,
    theta_eq_cellEnergy T, theta₂_eq_cellSquare T, (norm_nonneg _).trans hb, hb⟩
  · filter_upwards [h.1, h.square_absSummable] with ω he hs
    refine ⟨he, ?_, hs.of_norm, hs⟩
    simpa only [norm_cellEnergy] using he
  · simp only [norm_cellEnergy]
    exact h.2

end
end FixedChart
