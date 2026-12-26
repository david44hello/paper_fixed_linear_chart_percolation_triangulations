-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Finite
public import Mathlib.Probability.Independence.Integration

@[expose] public section

/-! # Local observables and independent disks
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open ProbabilityTheory
variable {T : PeriodicTriangulation}

/-- Constancy on finite cylinders, including cylinders of probability zero. -/
def LocalOn {V : Type} (S : Finset V) (X : (V → Bool) → ℝ) : Prop :=
  ∀ ω ξ, (∀ v ∈ S, ω v = ξ v) → X ω = X ξ

theorem LocalOn.integrable {S : Finset T.V} {X : (T.V → Bool) → ℝ} (h : LocalOn S X) :
    Integrable X T.critMeasure := by
  have := prob T
  let g : (S → Bool) → ℝ := fun a => X (extendFalse S a)
  have he : X = g ∘ S.restrict := by
    funext ω
    exact h ω _ (fun v hv => by simp [extendFalse, Finset.restrict, hv])
  rw [he]
  obtain ⟨B, hB⟩ := (Set.finite_range (fun a => ‖g a‖)).bddAbove
  have hm : Measurable g := measurable_of_finite g
  exact Integrable.of_bound (hm.comp (Finset.measurable_restrict S)).aestronglyMeasurable B
    (Eventually.of_forall fun ω => hB (Set.mem_range_self (S.restrict ω)))

theorem LocalOn.factor {S U : Finset T.V} {X Y : (T.V → Bool) → ℝ}
    (hx : LocalOn S X) (hy : LocalOn U Y) (hd : Disjoint S U) :
    (∫ ω, X ω * Y ω ∂T.critMeasure) =
      (∫ ω, X ω ∂T.critMeasure) * (∫ ω, Y ω ∂T.critMeasure) := by
  have := prob T
  have hi : IndepFun X Y T.critMeasure := by
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro A B _ _
    have hX : DependsOnFinset (X ⁻¹' A) S :=
      fun a b he => by simp only [Set.mem_preimage, hx a b he]
    have hY : DependsOnFinset (Y ⁻¹' B) U :=
      fun a b he => by simp only [Set.mem_preimage, hy a b he]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))).mp
    rw [ENNReal.toReal_mul]
    exact percMeasure_inter_eq_mul_of_disjoint T PeriodicTriangulation.halfParam hd hX hY
  exact hi.integral_mul_eq_mul_integral (hx.integrable (T := T)).1 (hy.integrable (T := T)).1

theorem local_statistic (hc : VertexCovered T) (p : Patch T) (F : ℝ → ℝ) :
    LocalOn (frozen p) (fun ω => F (localMax p ω)) :=
  fun ω ξ he => congrArg F (local_eq hc p ω ξ he)

theorem local_integrable (hc : VertexCovered T) (p : Patch T) (F : ℝ → ℝ) :
    Integrable (fun ω => F (localMax p ω)) T.critMeasure :=
  (local_statistic hc p F).integrable

/-- Dependence of a flag on a finite set disjoint from the frozen disk
suffices. There is no independence assumption between flags. -/
theorem flag_integral (hc : VertexCovered T) (p : Patch T) (F : ℝ → ℝ)
    {A : Set (T.V → Bool)} {U : Finset T.V} (ha : DependsOnFinset A U)
    (hd : Disjoint U (frozen p)) :
    (∫ ω, A.indicator (fun ξ => F (localMax p ξ)) ω ∂T.critMeasure) =
      T.critMeasure.real A * ∫ ω, F (localMax p ω) ∂T.critMeasure := by
  have := prob T
  have hm : MeasurableSet A := by
    have he : A = U.restrict ⁻¹' {a | extendFalse U a ∈ A} := by
      ext ω
      exact ha ω _ (fun v hv => by simp [extendFalse, Finset.restrict, hv])
    rw [he]
    exact (Finset.measurable_restrict U) MeasurableSet.of_discrete
  have hi : LocalOn U (A.indicator (fun _ => (1 : ℝ))) := by
    intro ω ξ he
    simp only [Set.indicator, ha ω ξ he]
  have h := LocalOn.factor (T := T) hi (local_statistic hc p F) hd
  rw [integral_indicator_const _ hm, smul_eq_mul, mul_one] at h
  rw [← h]
  exact integral_congr_ae (Eventually.of_forall (fun ω => by
    by_cases hw : ω ∈ A <;> simp [hw]))

end
end FixedChart
