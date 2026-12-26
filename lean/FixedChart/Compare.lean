-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Locality
public import FixedChart.SmallMesh
public import FixedChart.LargeRim

@[expose] public section

/-! # Comparison of one localized energy with the maximal field and transport error
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open BulkTransport.Dual

variable (T : PeriodicTriangulation)

def energy (μ : ℂ) (f : ℂ → ℝ) (β ε : ℝ) (ω : T.V → Bool) : ℝ :=
  ∑' l, ‖cutQ T μ f β ε ω l‖ ^ 2

theorem mean_energy (μ : ℂ) (f : ℂ → ℝ) (β ε : ℝ) :
    largeEnergy T μ f β ε = ∫ ω, energy T μ f β ε ω ∂T.critMeasure := by
  simp only [largeEnergy, energy, cutQ, apply_ite norm, norm_zero, ite_pow, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

theorem energy_nonneg (μ : ℂ) (f : ℂ → ℝ) (β ε : ℝ) (ω : T.V → Bool) :
    0 ≤ energy T μ f β ε ω := tsum_nonneg fun _ => sq_nonneg _

def contributing (μ : ℂ) (f : ℂ → ℝ) (β ε : ℝ) (ω : T.V → Bool) :=
  Function.support (cutQ T μ f β ε ω)

variable {T}

/-- Count all labels which can contribute for a single allowed extension.
This event only uses the frozen colors. -/
def many (p : Patch T) (K : ℕ) : Set (T.V → Bool) :=
  {ω | ∃ η, Extends p ω η ∧ ∃ s : Finset T.Label, K < s.card ∧
      ∀ l ∈ s, Leaves p η l ∧ weighted (T := T) p.w η l ≠ 0}

/-- Uniform tightness needed in the last section, a consequence of the
exponential tail in Lemma 4.1. -/
def Tight (T : PeriodicTriangulation) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ p : Patch T,
    p.d = T.dMax → R₀ ≤ p.R → T.critMeasure (many p K) ≤ ENNReal.ofReal δ

variable {β s ε : ℝ} {x μ : ℂ} {g : ℂ → ℝ} {p : Patch T}

/-- Nonzero cut sums are exactly corresponding full field values. -/
theorem cut_nonzero {ω : T.V → Bool} {l : T.Label}
    (hl : l ∈ contributing T μ g β ε ω) :
    T.IsActiveLabel ω l ∧ large T ε β l ∧
      cutQ T μ g β ε ω l = fieldQ T ε μ g ω l := by
  change cutQ T μ g β ε ω l ≠ 0 at hl
  unfold cutQ at *
  split at hl
  · rename_i h
    exact ⟨h.1, h.2, ite_eq_left h⟩
  · exact (hl rfl).elim

theorem finite_contributing
    (hw : ∀ ω l, weighted (T := T) p.w ω l = fieldQ T ε μ g ω l)
    (β : ℝ) (ω : T.V → Bool) : (contributing T μ g β ε ω).Finite := by
  obtain ⟨A,hA⟩ := finite_labels T ω p.w.support
  refine A.finite_toSet.subset ?_
  intro l hl
  by_contra hn
  have h := (cut_nonzero hl).2.2
  apply hl
  rw [h, ← hw]
  exact Finset.sum_eq_zero fun t ht => by simp [hA l hn t ht]

theorem energy_sum {ω : T.V → Bool} (hf : (contributing T μ g β ε ω).Finite) :
    energy T μ g β ε ω = ∑ l ∈ hf.toFinset, ‖cutQ T μ g β ε ω l‖ ^ 2 := by
  refine tsum_eq_sum fun l hl => ?_
  have hz : cutQ T μ g β ε ω l = 0 := by
    by_contra hn
    exact hl (hf.mem_toFinset.mpr hn)
  simp [hz]

theorem live_leaves (hrim : ComponentRimsStatement T) (hs : 0 < s)
    (hb : 100*s < β) (he : 0 < ε) (hR : p.R = 6*s/ε)
    (hw : ∀ ω l, weighted (T := T) p.w ω l = fieldQ T ε μ g ω l)
    {ω : T.V → Bool} {l : T.Label} (hl : l ∈ contributing T μ g β ε ω) :
    Leaves p ω l ∧ weighted (T := T) p.w ω l ≠ 0 := by
  obtain ⟨ha, hd, h⟩ := cut_nonzero hl
  refine ⟨large_leaves hrim hs hb he hR ha hd, ?_⟩
  rw [hw, ← h]
  exact hl

theorem energy_max (hrim : ComponentRimsStatement T) (hs : 0 < s)
    (hb : 100*s < β) (he : 0 < ε) (hR : p.R = 6*s/ε)
    (hw : ∀ ω l, weighted (T := T) p.w ω l = fieldQ T ε μ g ω l)
    {ω : T.V → Bool} (hω : FiniteClusters T ω) :
    energy T μ g β ε ω ≤ localMax p ω ^ 2 := by
  let hf := finite_contributing hw β ω
  refine energy_le p ⟨ω,⟨hω,fun _ _ => rfl⟩,hf.toFinset,fun l hl =>
    (live_leaves hrim hs hb he hR hw (hf.mem_toFinset.mp hl)).1, ?_⟩
  rw [energy_sum hf]
  exact Finset.sum_congr rfl fun l hl => by rw [hw, (cut_nonzero (hf.mem_toFinset.mp hl)).2.2]

theorem count_many (hrim : ComponentRimsStatement T) (hs : 0 < s)
    (hb : 100*s < β) (he : 0 < ε) (hR : p.R = 6*s/ε)
    (hw : ∀ ω l, weighted (T := T) p.w ω l = fieldQ T ε μ g ω l)
    {ω : T.V → Bool} (hω : FiniteClusters T ω) {K : ℕ}
    (hk : K < (contributing T μ g β ε ω).ncard) : ω ∈ many p K := by
  let hf := finite_contributing hw β ω
  refine ⟨ω,⟨hω,fun _ _ => rfl⟩,hf.toFinset,?_,fun l hl =>
    live_leaves hrim hs hb he hR hw (hf.mem_toFinset.mp hl)⟩
  simpa only [Set.ncard_eq_toFinset_card _ hf] using hk

theorem reaches_plane (he : 0 < ε) (hs : 0 < s) (hx : p.x = x / (ε : ℂ))
    (hR : p.R = 6*s/ε) {ω : T.V → Bool} {l : T.Label} (hl : Leaves p ω l) :
    (plane T ε x s g).reaches ω l := by
  obtain ⟨c,P,hP,v,hv,hfar⟩ := hl
  refine ⟨c,P,hP,v,hv,?_⟩
  rw [show (ε : ℂ) * T.pos v - x = (ε : ℂ) * (T.pos v - p.x) by
    rw [hx, mul_sub, mul_div_cancel₀ _ (by exact_mod_cast he.ne')], norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos he]
  have h := mul_lt_mul_of_pos_left hfar he
  have heq := (eq_div_iff he.ne').mp hR
  linarith

theorem residual_bound {a b : ℂ} (hi : a.im = 0) (ha : a.re ≤ 0)
    (heq : a.re ^ 2 - a.re = ‖b‖ ^ 2) (hμ : ‖parameter a b‖ < 1)
    {ω : T.V → Bool} {l : T.Label} {ξ : ℝ}
    (hre : (plane T ε x s g).reaches ω l) (hok : ω ∉ (plane T ε x s g).failure a b ξ) :
    ‖fieldQ T ε (parameter a b) g ω l‖ ≤ 2 * ξ := by
  let U := T.UfieldInf (sample T ε g) ω l
  let Q := T.QfieldInf (sample T ε g) ω l
  let V := U + Q
  let r := (ε : ℂ) * Q - a * ((ε : ℂ) * V) - b * conj ((ε : ℂ) * V)
  have hr : ‖r‖ ≤ ξ := le_of_not_gt fun h => hok ⟨l,hre,h⟩
  have hid : fieldQ T ε (parameter a b) g ω l = r - parameter a b * conj r := by
    change (ε : ℂ) * (Q + parameter a b * conj U) = _
    rw [field_transform hi ha heq U Q]
    simp only [r, V, map_mul, map_sub, Complex.conj_ofReal]
    ring
  rw [hid]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_conj]
  linarith [mul_le_of_le_one_left (norm_nonneg r) hμ.le]

end
end FixedChart
