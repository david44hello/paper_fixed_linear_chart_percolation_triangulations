-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import Mathlib
public import FixedChart.Defs
public import FixedChart.Locality
public import FixedChart.Subdivide
public import FixedChart.Mesh

@[expose] public section

/-! # Second-moment contraction by subdivision and finite independence
Section 4, version 1. -/

set_option autoImplicit false

open MeasureTheory BulkTransport PercolationRSW
open scoped Classical

namespace FixedChart
noncomputable section

/-- On the exceptional event, ordinary subdivision and Cauchy--Schwarz
reduce the parent energy to a sum of child energies. Each child separately
is independent of the exceptional event. -/
theorem second_step {T : PeriodicTriangulation}
    (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (p : Patch T) {m : ℕ} (c : Fin m → Patch T)
    (hd : ∀ i, (c i).d = p.d)
    (hx : ∀ i, ‖(c i).x - p.x‖ ≤ p.R / 3)
    (hR : ∀ i, (c i).R ≤ p.R / 20)
    (hw : ∀ t, ∑ i, (c i).w t = p.w t)
    (A : Set (T.V → Bool)) {U : Finset T.V}
    (ha : DependsOnFinset A U)
    (hdisj : ∀ i, Disjoint U (frozen (c i)))
    (hsmall : (m : ℝ) * T.critMeasure.real A ≤ 1 / 2)
    {C : ℝ}
    (hgood : (∫ ω, (Aᶜ).indicator (fun ξ => localMax p ξ ^ 2) ω
      ∂T.critMeasure) ≤ C * budget p) :
    (∫ ω, localMax p ω ^ 2 ∂T.critMeasure) ≤
      (1/2 : ℝ) * (∑ i, ∫ ω, localMax (c i) ω ^ 2 ∂T.critMeasure) +
        C * budget p := by
  have hA : MeasurableSet A := by
    have he : A = U.restrict ⁻¹' {a | extendFalse U a ∈ A} := by
      ext ω
      exact ha ω _ (fun v hv => by simp [extendFalse, Finset.restrict, hv])
    rw [he]
    exact (Finset.measurable_restrict U) MeasurableSet.of_discrete
  let X (i : Fin m) := A.indicator (fun ξ => localMax (c i) ξ ^ 2)
  let Y := (Aᶜ).indicator (fun ξ => localMax p ξ ^ 2)
  have hY : Integrable Y T.critMeasure :=
    (local_integrable hc p (fun z => z ^ 2)).indicator hA.compl
  have hpoint (ω : T.V → Bool) :
      localMax p ω ^ 2 ≤ (m : ℝ) * (∑ i, X i ω) + Y ω := by
    by_cases hω : ω ∈ A
    · have hp : 0 ≤ localMax p ω := Real.sqrt_nonneg _
      have hsq :
          (∑ i, localMax (c i) ω) ^ 2 ≤
            ((Finset.univ : Finset (Fin m)).card : ℝ) *
              ∑ i, localMax (c i) ω ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ : Fin m => (1 : ℝ)) (fun i => localMax (c i) ω)
      rw [Finset.card_univ, Fintype.card_fin] at hsq
      simpa [X, Y, Set.indicator, hω] using
        (pow_le_pow_left₀ hp (subdivide_all hc rsw p c ω hd hx hR hw) 2).trans hsq
    · simp [X, Y, hω]
  have hsum (s : Finset (Fin m)) :
      Integrable (fun ω => ∑ i ∈ s, X i ω) T.critMeasure ∧
      (∫ ω, (∑ i ∈ s, X i ω) ∂T.critMeasure) =
        T.critMeasure.real A *
          (∑ i ∈ s, ∫ ω, localMax (c i) ω ^ 2 ∂T.critMeasure) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, mul_zero]
      exact ⟨integrable_zero _ _ _, by rw [integral_zero]⟩
    | @insert i s hi ih =>
      have hXi : Integrable (X i) T.critMeasure :=
        (local_integrable hc (c i) (fun z => z ^ 2)).indicator hA
      have hflag : (∫ ω, X i ω ∂T.critMeasure) =
          T.critMeasure.real A *
            (∫ ω, localMax (c i) ω ^ 2 ∂T.critMeasure) :=
        flag_integral hc (c i) (fun z => z ^ 2) ha (hdisj i)
      simp only [Finset.sum_insert hi]
      refine ⟨hXi.add ih.1, ?_⟩
      rw [integral_add hXi ih.1, hflag, ih.2, mul_add]
  obtain ⟨hs, he⟩ := hsum Finset.univ
  have hnonneg :
      0 ≤ ∑ i, ∫ ω, localMax (c i) ω ^ 2 ∂T.critMeasure :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  calc
    _ ≤ ∫ ω, ((m : ℝ) * (∑ i, X i ω) + Y ω) ∂T.critMeasure :=
      integral_mono (local_integrable hc p (fun z => z ^ 2))
        ((hs.const_mul (m : ℝ)).add hY) hpoint
    _ = (m : ℝ) * T.critMeasure.real A *
          (∑ i, ∫ ω, localMax (c i) ω ^ 2 ∂T.critMeasure) +
          (∫ ω, Y ω ∂T.critMeasure) := by
      rw [integral_add (hs.const_mul (m : ℝ)) hY,
        integral_const_mul, he, ← mul_assoc]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hsmall hnonneg) hgood

end
end FixedChart
