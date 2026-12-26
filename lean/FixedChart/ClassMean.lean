-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Mesh
public import FixedChart.ClassPower
public import FixedChart.Locality

@[expose] public section

/-! # The moment estimate for a single grid class
Section 5, version 1. -/

set_option autoImplicit false

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped BigOperators Classical

namespace FixedChart
noncomputable section

private theorem class_integral_sum {ι Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, (∑ i ∈ s, f i ω) ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨integrable_zero _ _ _, by rw [integral_zero]⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨(hf i).add ih.1, ?_⟩
    rw [integral_add (hf i) ih.1, ih.2]

/-- Integrate the power estimate within one class of disjoint child disks.
Each pure power retains its own flag. For mixed products the flags can be
discarded before using independence of the two child samples. -/
theorem class_mean {T : PeriodicTriangulation} (hc : VertexCovered T) {n k : ℕ} (hk : 0 < k)
    (p : Patch T) (c : Fin n → Patch T) (s : Finset (Fin n)) (A : Fin n → Set (T.V → Bool))
    (hloc : ∀ i, DependsOnFinset (A i) (frozen p \ frozen (c i)))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (frozen (c i)) (frozen (c j)))
    {δ C : ℝ} (hC : 0 < C) (ha : ∀ i, T.critMeasure.real (A i) ≤ δ)
    (hs : ∀ i, budget (c i) ≤ budget p)
    (hM : ∀ i, (∫ ω, localMax (c i) ω ^ (2*k) ∂T.critMeasure) ≤ C * budget (c i)^k) :
    (∫ ω, (∑ i ∈ s, if ω ∈ A i then localMax (c i) ω else 0)^(2*(2*k)) ∂T.critMeasure) ≤
    2^(2*(2*k)) * δ * (∑ i ∈ s, ∫ ω, localMax (c i) ω ^ (2*(2*k)) ∂T.critMeasure) +
      ((2 * (n : ℝ)^2)^(2*(2*k)) * (n : ℝ)^2 * C^2) * budget p^(2*k) := by
  let q : ℕ := 2*k
  have hq : 0 < q := by unfold q; omega
  have h2q : 2*q ≠ 0 := by omega
  let a := (2 : ℝ)^(2*q)
  let b := (2 * (n : ℝ)^2)^(2*q)
  have ha0 : 0 ≤ a := by unfold a; positivity
  have hb0 : 0 ≤ b := by unfold b; positivity
  let pairs := (s ×ˢ s).filter (fun z => z.1 < z.2)
  have hsn : s.card ≤ n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ s)
  have hcard : pairs.card ≤ n^2 := by
    have hsub : pairs ⊆ s ×ˢ s := Finset.filter_subset _ _
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product, sq]
    exact Nat.mul_le_mul hsn hsn
  let u (i : Fin n) (ω : T.V → Bool) : ℝ :=
    if ω ∈ A i then localMax (c i) ω else 0
  let X (i : Fin n) (ω : T.V → Bool) := u i ω ^ (2*q)
  let Y (z : Fin n × Fin n) (ω : T.V → Bool) :=
    localMax (c z.1) ω ^ q * localMax (c z.2) ω ^ q
  have hx (i : Fin n) (ω : T.V → Bool) : 0 ≤ localMax (c i) ω :=
    Real.sqrt_nonneg _
  have hu_bounds (i : Fin n) (ω : T.V → Bool) :
      0 ≤ u i ω ∧ u i ω ≤ localMax (c i) ω := by
    unfold u
    split
    · exact ⟨hx i ω, le_rfl⟩
    · exact ⟨le_rfl, hx i ω⟩
  -- A common finite sample suffices even without containment of the child disks.
  let U := frozen p ∪ Finset.univ.biUnion (fun i : Fin n => frozen (c i))
  have hmax (i : Fin n) : LocalOn U (localMax (c i)) := by
    intro ω ξ he
    apply local_eq hc (c i) ω ξ
    intro v hv
    exact he v (Finset.mem_union.mpr (Or.inr
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩)))
  have hu (i : Fin n) : LocalOn U (u i) := by
    intro ω ξ he
    have he' := hloc i ω ξ (fun v hv =>
      he v (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hv).1)))
    simp only [u, he', hmax i ω ξ he]
  have hleft :
      Integrable (fun ω => (∑ i ∈ s, u i ω) ^ (2*q)) T.critMeasure := by
    apply LocalOn.integrable (T := T) (S := U)
    intro ω ξ he
    have hsum : (∑ i ∈ s, u i ω) = ∑ i ∈ s, u i ξ :=
      Finset.sum_congr rfl fun i _ => hu i ω ξ he
    exact congrArg (fun x : ℝ => x ^ (2*q)) hsum
  have hX (i : Fin n) : Integrable (X i) T.critMeasure := by
    apply LocalOn.integrable (T := T) (S := U)
    intro ω ξ he
    simp only [X, hu i ω ξ he]
  have hY (z : Fin n × Fin n) : Integrable (Y z) T.critMeasure := by
    apply LocalOn.integrable (T := T) (S := U)
    intro ω ξ he
    simp only [Y, hmax z.1 ω ξ he, hmax z.2 ω ξ he]
  have hsumX := class_integral_sum s X hX
  have hsumY := class_integral_sum pairs Y hY
  -- Apply the deterministic class estimate and discard the mixed flags.
  have hdom (ω : T.V → Bool) :
      (∑ i ∈ s, u i ω) ^ (2*q) ≤
        a * (∑ i ∈ s, X i ω) + b * (∑ z ∈ pairs, Y z ω) := by
    refine (class_power hq s hsn (fun i => u i ω)
      (fun i _ => (hu_bounds i ω).1)).trans ?_
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hb0)
    refine Finset.sum_le_sum fun z _ => ?_
    change (u z.1 ω * u z.2 ω) ^ q ≤
      localMax (c z.1) ω ^ q * localMax (c z.2) ω ^ q
    rw [← mul_pow]
    exact pow_le_pow_left₀
      (mul_nonneg (hu_bounds z.1 ω).1 (hu_bounds z.2 ω).1)
      (mul_le_mul (hu_bounds z.1 ω).2 (hu_bounds z.2 ω).2
        (hu_bounds z.2 ω).1 (hx z.1 ω)) q
  -- A flag is independent of the maximum in its own child disk.
  have hpure (i : Fin n) :
      (∫ ω, X i ω ∂T.critMeasure) ≤
        δ * (∫ ω, localMax (c i) ω ^ (2*q) ∂T.critMeasure) := by
    have hdis : Disjoint (frozen p \ frozen (c i)) (frozen (c i)) := by
      rw [Finset.disjoint_left]
      intro v hv
      exact (Finset.mem_sdiff.mp hv).2
    have he : X i = (A i).indicator (fun ω => localMax (c i) ω ^ (2*q)) := by
      funext ω
      by_cases hw : ω ∈ A i
      · simp [X, u, hw]
      · simp [X, u, hw, zero_pow h2q]
    rw [he]
    refine (flag_integral hc (c i) (fun x => x ^ (2*q)) (hloc i) hdis).le.trans ?_
    exact mul_le_mul_of_nonneg_right (ha i)
      (integral_nonneg fun ω => pow_nonneg (hx i ω) (2*q))
  have hpureSum :
      (∫ ω, (∑ i ∈ s, X i ω) ∂T.critMeasure) ≤
        δ * (∑ i ∈ s, ∫ ω, localMax (c i) ω ^ (2*q) ∂T.critMeasure) := by
    rw [hsumX.2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hpure i
  -- Factor each mixed product and apply the lower moment estimate twice.
  have hm (i : Fin n) :
      (∫ ω, localMax (c i) ω ^ q ∂T.critMeasure) ≤ C * budget p ^ k :=
    (hM i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (budget_nonneg (c i)) (hs i) k) hC.le)
  have hpair (z : Fin n × Fin n) (hz : z ∈ pairs) :
      (∫ ω, Y z ω ∂T.critMeasure) ≤ (C * budget p ^ k)^2 := by
    obtain ⟨hzs, hlt⟩ := Finset.mem_filter.mp hz
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hzs
    have hdis := hd z.1 hi z.2 hj (ne_of_lt hlt)
    refine (LocalOn.factor (T := T)
      (local_statistic hc (c z.1) (fun x => x ^ q))
      (local_statistic hc (c z.2) (fun x => x ^ q)) hdis).le.trans ?_
    rw [sq (C * budget p ^ k)]
    exact mul_le_mul (hm z.1) (hm z.2)
      (integral_nonneg fun ω => pow_nonneg (hx z.2 ω) q)
      (mul_nonneg hC.le (pow_nonneg (budget_nonneg p) k))
  have hmixedSum :
      (∫ ω, (∑ z ∈ pairs, Y z ω) ∂T.critMeasure) ≤
        (n : ℝ)^2 * (C * budget p ^ k)^2 := by
    rw [hsumY.2]
    refine (Finset.sum_le_sum hpair).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg _)
  have hsquare : (C * budget p ^ k)^2 = C^2 * budget p ^ q := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]
  change (∫ ω, (∑ i ∈ s, u i ω) ^ (2*q) ∂T.critMeasure) ≤
    a * δ * (∑ i ∈ s, ∫ ω, localMax (c i) ω ^ (2*q) ∂T.critMeasure) +
      (b * (n : ℝ)^2 * C^2) * budget p ^ q
  calc
    _ ≤ ∫ ω, a * (∑ i ∈ s, X i ω) + b * (∑ z ∈ pairs, Y z ω) ∂T.critMeasure :=
      integral_mono_ae hleft
        ((hsumX.1.const_mul a).add (hsumY.1.const_mul b))
        (Eventually.of_forall hdom)
    _ = a * (∫ ω, (∑ i ∈ s, X i ω) ∂T.critMeasure) +
        b * (∫ ω, (∑ z ∈ pairs, Y z ω) ∂T.critMeasure) := by
      rw [integral_add (hsumX.1.const_mul a) (hsumY.1.const_mul b),
        integral_const_mul, integral_const_mul]
    _ ≤ a * (δ * (∑ i ∈ s, ∫ ω, localMax (c i) ω ^ (2*q) ∂T.critMeasure)) +
        b * ((n : ℝ)^2 * (C * budget p ^ k)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hpureSum ha0)
        (mul_le_mul_of_nonneg_left hmixedSum hb0)
    _ = _ := by simp only [hsquare, mul_assoc]

end
end FixedChart
