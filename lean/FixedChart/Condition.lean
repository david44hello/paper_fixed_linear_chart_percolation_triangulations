-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Finite
public import FixedChart.Locality
public import PercolationRSW.HarrisFKG

@[expose] public section

/-! # Prescribing the two cap hub colors
Version 1. -/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory PercolationRSW
open scoped BigOperators Classical

namespace FixedChart
noncomputable section

/-- Retain the colors on `U` and prescribe opposite colors at the two hubs. -/
def prescribe {T : PeriodicTriangulation} {V : Type} (U : Finset T.V)
    (e : V ≃ (↥U ⊕ Bool)) (a : Bool) (ω : T.V → Bool) (v : V) : Bool :=
  match e v with
  | .inl u => ω u.val
  | .inr b => if b then a else !a

/-- The restriction of the critical coloring to a finite set is uniform. -/
private theorem fair_restrict_integral {T : PeriodicTriangulation} (U : Finset T.V)
    (G : (U → Bool) → ℝ) :
    (∫ ω, G (U.restrict ω) ∂T.critMeasure) =
      (1 / (2 ^ U.card : ℝ)) * ∑ f, G f := by
  let coin : Measure Bool :=
    bernoulliMeasure true false PeriodicTriangulation.halfParam
  have hmap : Measure.map U.restrict T.critMeasure =
      Measure.pi (fun _ : U => coin) :=
    Measure.infinitePi_map_restrict (μ := fun _ : T.V => coin)
  have hw (b : Bool) : coin {b} = ENNReal.ofReal (1 / 2) := by
    unfold coin
    rw [bernoulliMeasure_singleton_bool]
    cases b <;> norm_num [bitWeight, PeriodicTriangulation.halfParam]
  have hpoint (f : U → Bool) :
      (Measure.pi (fun _ : U => coin)).real {f} = 1 / (2 ^ U.card : ℝ) := by
    have hpi : ({f} : Set (U → Bool)) =
        Set.univ.pi (fun u => ({f u} : Set Bool)) := by
      ext g
      constructor
      · intro hg u _
        exact congrFun (show g = f from hg) u
      · intro hg
        exact funext fun u => hg u trivial
    rw [Measure.real, hpi, Measure.pi_pi]
    simp_rw [hw]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num), div_pow, one_pow]
  have hm : Measurable G := measurable_of_finite G
  rw [← integral_map (Finset.measurable_restrict U).aemeasurable
    hm.aestronglyMeasurable, hmap, integral_fintype (f := G) (μ := Measure.pi (fun _ : U => coin))
      (by unfold coin; exact Integrable.of_finite), Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [smul_eq_mul]
  exact congrArg (fun r : ℝ => r * G f) (hpoint f)

/-- Prescribing the two hub colors costs at most a factor of four
in the expectation of any nonnegative observable. -/
theorem prescribed_le {T : PeriodicTriangulation} {V : Type} [Fintype V] [DecidableEq V] (U : Finset T.V)
    (e : V ≃ (↥U ⊕ Bool)) (a : Bool) (F : (V → Bool) → ℝ) (h : ∀ ω, 0 ≤ F ω) :
    Integrable (fun ω => F (prescribe (T := T) U e a ω)) T.critMeasure ∧
    (∫ ω, F (prescribe (T := T) U e a ω) ∂T.critMeasure) ≤
      4 * ((1 / (2 ^ Fintype.card V : ℝ)) * ∑ η, F η) := by
  let j (f : U → Bool) (v : V) : Bool :=
    Sum.elim f (fun b : Bool => if b then a else !a) (e v)
  have hj : Function.Injective j := by
    intro f g hfg
    funext u
    simpa [j] using congrFun hfg (e.symm (Sum.inl u))
  have heq : (fun ω => F (prescribe (T := T) U e a ω)) =
      (fun ω : T.V → Bool => F (j (U.restrict ω))) := by
    funext ω
    apply congrArg F
    funext v
    unfold prescribe j
    cases e v <;> rfl
  rw [heq]
  constructor
  · apply LocalOn.integrable (T := T) (S := U)
    intro ω ξ he
    have hr : U.restrict ω = U.restrict ξ :=
      funext fun u => he u.val u.property
    exact congrArg (fun f => F (j f)) hr
  · have hsum : (∑ f : U → Bool, F (j f)) ≤ ∑ η : V → Bool, F η := by
      rw [← Finset.sum_image hj.injOn]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => h x)
    have hcard : Fintype.card V = U.card + 2 := by
      rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_coe, Fintype.card_bool]
    calc
      (∫ ω, F (j (U.restrict ω)) ∂T.critMeasure)
          = (1 / (2 ^ U.card : ℝ)) * ∑ f : U → Bool, F (j f) :=
        fair_restrict_integral (T := T) U (fun f => F (j f))
      _ ≤ (1 / (2 ^ U.card : ℝ)) * ∑ η : V → Bool, F η :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 4 * ((1 / (2 ^ Fintype.card V : ℝ)) * ∑ η, F η) := by
        rw [hcard, pow_add]
        field_simp <;> ring

end
end FixedChart
