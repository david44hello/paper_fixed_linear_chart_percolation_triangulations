-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.ClassMean
public import FixedChart.ArmBounds

@[expose] public section

/-! # Aggregation of the 400 grid classes
Section 5, version 1. -/

set_option autoImplicit false

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped BigOperators Classical

namespace FixedChart
noncomputable section

private theorem sum_colors_const (x : ℝ) :
    (∑ _a : Fin 20 × Fin 20, x) = 400 * x := by
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  norm_num [Fintype.card_prod, Fintype.card_fin]

/-- Bound the total by 400 times the largest class sum, then retain
the power of that class in the sum of all class powers. -/
private theorem color_power (q : ℕ) (f : Fin 20 × Fin 20 → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    (∑ a, f a) ^ q ≤ (400 : ℝ) ^ q * ∑ a, f a ^ q := by
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image Finset.univ f
    ⟨(0, 0), Finset.mem_univ _⟩
  have hle : (∑ b, f b) ≤ 400 * f a :=
    (Finset.sum_le_sum hmax).trans_eq (sum_colors_const (f a))
  have hn : 0 ≤ ∑ b, f b := Finset.sum_nonneg fun b _ => hf b
  have hp := pow_le_pow_left₀ hn hle q
  rw [mul_pow] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun b => f b ^ q)
      (fun b _ => pow_nonneg (hf b) q) ha) (by positivity))

/-- Aggregate the arm-restricted subdivision estimate over the 400
grid classes. Within each class the frozen child samples are disjoint.
The pure contribution of each class is bounded by the full child sum. -/
theorem all_classes {T : PeriodicTriangulation} (hc : VertexCovered T)
    (rsw : AllScalesRSWStatement T) {n k : ℕ} (hk : 0 < k)
    (p : Patch T) (c : Fin n → Patch T) (χ : Fin n → Fin 20 × Fin 20)
    (hd : ∀ i, (c i).d = p.d) (hx : ∀ i, ‖(c i).x - p.x‖ ≤ p.R / 3)
    (hR : ∀ i, (c i).R ≤ p.R / 20) (hw : ∀ t, ∑ i, (c i).w t = p.w t)
    (hsep : ∀ i j, i ≠ j → χ i = χ j → Disjoint (frozen (c i)) (frozen (c j)))
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (ha : ∀ i, T.critMeasure.real (armFlag p (c i)) ≤ δ)
    (hs : ∀ i, budget (c i) ≤ budget p)
    (hM : ∀ i, (∫ ω, localMax (c i) ω ^ (2*k) ∂T.critMeasure) ≤ C * budget (c i)^k) :
    (∫ ω, localMax p ω ^ (2*(2*k)) ∂T.critMeasure) ≤
    ((400:ℝ)^(2*(2*k)+1)*2^(2*(2*k))) * δ *
      (∑ i, ∫ ω, localMax (c i) ω ^ (2*(2*k)) ∂T.critMeasure) +
      ((400:ℝ)^(2*(2*k)+1) * (2 * (n : ℝ)^2)^(2*(2*k)) * (n : ℝ)^2 * C^2) *
        budget p^(2*k) := by
  let q : ℕ := 2*(2*k)
  let s (a : Fin 20 × Fin 20) : Finset (Fin n) :=
    Finset.univ.filter (fun i => χ i = a)
  let A (i : Fin n) := armFlag p (c i)
  let u (i : Fin n) (ω : T.V → Bool) : ℝ :=
    if ω ∈ A i then localMax (c i) ω else 0
  let S (a : Fin 20 × Fin 20) (ω : T.V → Bool) :=
    ∑ i ∈ s a, u i ω
  have hloc (i : Fin n) : DependsOnFinset (A i) (frozen p \ frozen (c i)) :=
    arm_local hc p (c i) (hd i) (hx i) (hR i)
  have hmax (i : Fin n) (ω : T.V → Bool) : 0 ≤ localMax (c i) ω :=
    Real.sqrt_nonneg _
  have hu (i : Fin n) (ω : T.V → Bool) : 0 ≤ u i ω := by
    unfold u
    split
    · exact hmax i ω
    · exact le_rfl
  -- Split the flagged sum into the fibers of the coloring.
  have hdom (ω : T.V → Bool) :
      localMax p ω ^ q ≤ (400 : ℝ)^q * ∑ a, S a ω ^ q := by
    have hsplit : (∑ a, S a ω) = ∑ i, u i ω :=
      Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ) (t := Finset.univ)
        (g := χ) (f := fun i => u i ω)
        (fun i _ => Finset.mem_univ (χ i))
    have hsub : localMax p ω ≤ ∑ a, S a ω :=
      (subdivide_flags hc rsw p c ω hd hx hR hw).trans_eq hsplit.symm
    have hp : 0 ≤ localMax p ω := Real.sqrt_nonneg _
    refine (pow_le_pow_left₀ hp hsub q).trans ?_
    exact color_power q (fun a => S a ω)
      (fun _ => Finset.sum_nonneg fun i _ => hu i ω)
  -- A common finite sample determines every flagged class sum.
  let U := frozen p ∪ Finset.univ.biUnion (fun i : Fin n => frozen (c i))
  have hInt (a : Fin 20 × Fin 20) :
      Integrable (fun ω => S a ω ^ q) T.critMeasure := by
    apply LocalOn.integrable (T := T) (S := U)
    intro ω ξ he
    have heq : S a ω = S a ξ := by
      unfold S
      refine Finset.sum_congr rfl fun i _ => ?_
      have hf := hloc i ω ξ (fun v hv =>
        he v (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mp hv).1)))
      have hm := local_eq hc (c i) ω ξ (fun v hv =>
        he v (Finset.mem_union.mpr (Or.inr
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩))))
      simp only [u, hf, hm]
    exact congrArg (fun z : ℝ => z ^ q) heq
  let M (i : Fin n) := ∫ ω, localMax (c i) ω ^ q ∂T.critMeasure
  let B : ℝ := 2^q * δ * (∑ i, M i) +
    ((2 * (n : ℝ)^2)^q * (n : ℝ)^2 * C^2) * budget p^(2*k)
  have hcoeff : 0 ≤ (2 : ℝ)^q * δ := mul_nonneg (by positivity) hδ.le
  -- Apply the single-class estimate and enlarge its pure sum.
  have hbound (a : Fin 20 × Fin 20) :
      (∫ ω, S a ω ^ q ∂T.critMeasure) ≤ B := by
    have hdis : ∀ i ∈ s a, ∀ j ∈ s a, i ≠ j →
        Disjoint (frozen (c i)) (frozen (c j)) := by
      intro i hi j hj hij
      have hi' : χ i = a := (Finset.mem_filter.mp hi).2
      have hj' : χ j = a := (Finset.mem_filter.mp hj).2
      exact hsep i j hij (hi'.trans hj'.symm)
    have hfull : (∑ i ∈ s a, M i) ≤ ∑ i, M i := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (s a)) ?_
      intro i _ _
      exact integral_nonneg fun ω => pow_nonneg (hmax i ω) q
    refine (class_mean hc hk p c (s a) A hloc hdis hC ha hs hM).trans ?_
    unfold B
    exact add_le_add (mul_le_mul_of_nonneg_left hfull hcoeff) le_rfl
  -- Integrate finite sums of class powers.
  have hsum (t : Finset (Fin 20 × Fin 20)) :
      Integrable (fun ω => ∑ a ∈ t, S a ω ^ q) T.critMeasure ∧
      (∫ ω, (∑ a ∈ t, S a ω ^ q) ∂T.critMeasure) ≤ ∑ _a ∈ t, B := by
    induction t using Finset.induction_on with
    | empty =>
      constructor
      · simp only [Finset.sum_empty]
        exact integrable_zero _ _ _
      · simp
    | @insert a t hat ih =>
      simp only [Finset.sum_insert hat]
      refine ⟨(hInt a).add ih.1, ?_⟩
      rw [integral_add (hInt a) ih.1]
      exact add_le_add (hbound a) ih.2
  obtain ⟨hI, hB⟩ := hsum Finset.univ
  rw [sum_colors_const] at hB
  calc
    _ ≤ ∫ ω, (400 : ℝ)^q * (∑ a, S a ω ^ q) ∂T.critMeasure :=
      integral_mono (local_integrable hc p (fun z => z ^ q))
        (hI.const_mul ((400 : ℝ)^q)) hdom
    _ = (400 : ℝ)^q * (∫ ω, (∑ a, S a ω ^ q) ∂T.critMeasure) := by
      rw [integral_const_mul]
    _ ≤ (400 : ℝ)^q * (400 * B) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← pow_succ]
      simp only [B, M, q, mul_add, mul_assoc]

end
end FixedChart
