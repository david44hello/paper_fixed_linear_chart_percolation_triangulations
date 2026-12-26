-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Finite
public import FixedChart.Locality
public import FixedChart.Mesh

@[expose] public section

/-! # The good event estimate (4.2)
Version 1. -/

set_option autoImplicit false

open MeasureTheory BulkTransport PercolationRSW
open scoped Classical

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation}

/-- Every finite collection of leaving labels in an admissible extension
is represented by at most `K` terms from the colored caps. Different
terms may use the same cap. Taking `k = 0` allows an empty cap family. -/
def Represents (p : Patch T) (K : ℕ) {m : ℕ}
    (B : Fin m → (T.V → Bool) → ℝ) (ω : T.V → Bool) : Prop :=
  ∀ η, Extends p ω η → ∀ s : Finset T.Label,
    (∀ l ∈ s, Leaves p η l) →
    ∃ k : ℕ, k ≤ K ∧
      ∃ (σ : Fin k → Fin m) (lbl : Fin k → T.Label) (v : Fin k → ℂ),
        (∀ i, ‖v i‖ ^ 2 ≤ B (σ i) ω) ∧
        ∀ l ∈ s, weighted (T := T) p.w η l =
          ∑ i ∈ Finset.univ with lbl i = l, v i

/-- Cauchy--Schwarz within each label, followed by counting each
term at most once across the selected labels. -/
private theorem grouped_sq_le {ι : Type} [DecidableEq ι] {k : ℕ}
    (s : Finset ι) (lbl : Fin k → ι) (v : Fin k → ℂ) :
    (∑ l ∈ s, ‖∑ i ∈ Finset.univ with lbl i = l, v i‖ ^ 2) ≤
      (k : ℝ) * ∑ i, ‖v i‖ ^ 2 := by
  have hcs (a : Finset (Fin k)) :
      ‖∑ i ∈ a, v i‖ ^ 2 ≤ (k : ℝ) * ∑ i ∈ a, ‖v i‖ ^ 2 := by
    have ha : (a.card : ℝ) ≤ (k : ℝ) := by
      apply Nat.cast_le.mpr
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_le_card (Finset.subset_univ a)
    calc
      _ ≤ (∑ i ∈ a, ‖v i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le a v) 2
      _ ≤ (a.card : ℝ) * ∑ i ∈ a, ‖v i‖ ^ 2 := by
        simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul,
          mul_one] using
          Finset.sum_mul_sq_le_sq_mul_sq a
            (fun _ => (1 : ℝ)) (fun i => ‖v i‖)
      _ ≤ _ := mul_le_mul_of_nonneg_right ha
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ l ∈ s, (k : ℝ) *
        ∑ i ∈ Finset.univ with lbl i = l, ‖v i‖ ^ 2 :=
      Finset.sum_le_sum fun l _ => hcs _
    _ = (k : ℝ) * ∑ i, ∑ l ∈ s,
        (if lbl i = l then ‖v i‖ ^ 2 else 0) := by
      rw [← Finset.mul_sum]
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_)
        (Nat.cast_nonneg k)
      intro i _
      rw [Finset.sum_ite_eq s (lbl i)]
      split
      · exact le_rfl
      · exact sq_nonneg _

variable {p : Patch T} {K m : ℕ}
  {B : Fin m → (T.V → Bool) → ℝ}

/-- Every energy in the defining set of the local maximum satisfies
the cap bound, including energies from nonmaximizing extensions. -/
theorem represented_energy_le {ω : T.V → Bool}
    (hrep : Represents p K B ω) (hn : ∀ i, 0 ≤ B i ω)
    {e : ℝ} (he : e ∈ energies p ω) :
    e ≤ (K : ℝ) ^ 2 * ∑ i, B i ω := by
  obtain ⟨η, hη, s, hs, rfl⟩ := he
  obtain ⟨k, hk, σ, lbl, v, hv, hw⟩ := hrep η hη s hs
  have htotal : 0 ≤ ∑ j, B j ω :=
    Finset.sum_nonneg fun j _ => hn j
  have hterm (i : Fin k) : ‖v i‖ ^ 2 ≤ ∑ j, B j ω :=
    (hv i).trans (Finset.single_le_sum (f := fun j => B j ω)
      (fun j _ => hn j) (Finset.mem_univ (σ i)))
  calc
    (∑ l ∈ s, ‖weighted (T := T) p.w η l‖ ^ 2) =
        ∑ l ∈ s, ‖∑ i ∈ Finset.univ with lbl i = l, v i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [hw l hl]
    _ ≤ (k : ℝ) * ∑ i, ‖v i‖ ^ 2 := grouped_sq_le s lbl v
    _ ≤ (k : ℝ) * (∑ _i : Fin k, ∑ j, B j ω) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => hterm i) (Nat.cast_nonneg k)
    _ = (k : ℝ) ^ 2 * ∑ j, B j ω := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, pow_two, mul_assoc]
    _ ≤ (K : ℝ) ^ 2 * ∑ j, B j ω :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg k) (Nat.cast_le.mpr hk) 2)
        htotal

/-- The pointwise bound on a configuration admitting the representation. -/
theorem good_pointwise (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    {ω : T.V → Bool} (hrep : Represents p K B ω)
    (hn : ∀ i, 0 ≤ B i ω) :
    localMax p ω ^ 2 ≤ (K : ℝ) ^ 2 * ∑ i, B i ω :=
  represented_energy_le hrep hn (attained hc rsw p ω)

/-- Equation (4.2), with `A` denoting the exceptional event. -/
theorem good_indicator (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    {A : Set (T.V → Bool)}
    (hrep : ∀ ω ∉ A, Represents p K B ω)
    (hn : ∀ i ω, 0 ≤ B i ω) (ω : T.V → Bool) :
    (Aᶜ).indicator (fun ξ => localMax p ξ ^ 2) ω ≤
      (K : ℝ) ^ 2 * ∑ i, B i ω := by
  by_cases hω : ω ∈ Aᶜ
  · rw [Set.indicator_of_mem hω]
    exact good_pointwise hc rsw (hrep ω hω)
      (fun i => hn i ω)
  · rw [Set.indicator_of_notMem hω]
    exact mul_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun i _ => hn i ω)

/-- Integrating (4.2) with the prescribed-color Bessel bound for each
cap. Finite dependence of the exceptional event gives integrability
of the restricted local maximum. -/
theorem good_integral (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    {A : Set (T.V → Bool)} {U : Finset T.V}
    (ha : DependsOnFinset A U)
    (hrep : ∀ ω ∉ A, Represents p K B ω)
    (hInt : ∀ i, Integrable (B i) T.critMeasure)
    (hn : ∀ i ω, 0 ≤ B i ω)
    (hmean : ∀ i, (∫ ω, B i ω ∂T.critMeasure) ≤ 3 * budget p) :
    (∫ ω, (Aᶜ).indicator (fun ξ => localMax p ξ ^ 2) ω ∂T.critMeasure) ≤
      ((K : ℝ) ^ 2 * (m : ℝ) * 3) * budget p := by
  have hloc : LocalOn (U ∪ frozen p)
      ((Aᶜ).indicator (fun ξ => localMax p ξ ^ 2)) := by
    intro ω ξ he
    have heA := ha ω ξ
      (fun v hv => he v (Finset.mem_union.mpr (Or.inl hv)))
    have heM := local_eq hc p ω ξ
      (fun v hv => he v (Finset.mem_union.mpr (Or.inr hv)))
    simp only [Set.indicator, Set.mem_compl_iff, heA, heM]
  have hsum (s : Finset (Fin m)) :
      Integrable (fun ω => ∑ i ∈ s, B i ω) T.critMeasure ∧
      (∫ ω, (∑ i ∈ s, B i ω) ∂T.critMeasure) =
        ∑ i ∈ s, ∫ ω, B i ω ∂T.critMeasure := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨integrable_zero _ _ _, by rw [integral_zero]⟩
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      refine ⟨(hInt i).add ih.1, ?_⟩
      rw [integral_add (hInt i) ih.1, ih.2]
  calc
    _ ≤ ∫ ω, (K : ℝ) ^ 2 * (∑ i, B i ω) ∂T.critMeasure := by
      refine integral_mono (hloc.integrable (T := T))
        ((hsum Finset.univ).1.const_mul ((K : ℝ) ^ 2)) ?_
      intro ω
      exact good_indicator hc rsw hrep hn ω
    _ = (K : ℝ) ^ 2 * (∑ i, ∫ ω, B i ω ∂T.critMeasure) := by
      rw [integral_const_mul, (hsum Finset.univ).2]
    _ ≤ (K : ℝ) ^ 2 * (∑ _i : Fin m, 3 * budget p) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => hmean i) (sq_nonneg _)
    _ = ((K : ℝ) ^ 2 * (m : ℝ) * 3) * budget p := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end
end FixedChart
