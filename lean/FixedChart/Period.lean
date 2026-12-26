-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Failures
public import PercolationRSW.HarrisFKG

@[expose] public section

/-! # Translation of half-plane triples by lattice periods -/

set_option autoImplicit false

open MeasureTheory PercolationRSW SimpleGraph
open scoped Classical

namespace FixedChart
noncomputable section
namespace Collar

def shiftedHalf (T : PeriodicTriangulation) (z n : ℂ) (r s : ℝ) :=
  triple T {u | 0 < inner ℝ n (T.pos u - z)} z r s

/-- Extend translation invariance on finite cylinders to the product law. -/
private theorem shiftConfig_preserves (T : PeriodicTriangulation) (a : ℤ × ℤ) :
    MeasurePreserving (shiftConfig T a) T.critMeasure T.critMeasure := by
  letI : IsProbabilityMeasure T.critMeasure := FixedChart.prob T
  have hm : Measurable (shiftConfig T a) := by
    unfold shiftConfig
    apply measurable_pi_lambda
    intro v
    exact measurable_pi_apply (T.shiftV a v)
  let C : Set (Set (T.V → Bool)) :=
    {A | MeasurableSet A ∧ ∃ S : Finset T.V, DependsOnFinset A S}
  have hgen : (inferInstance : MeasurableSpace (T.V → Bool)) =
      MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · change (⨆ v : T.V, MeasurableSpace.comap (fun ω : T.V → Bool => ω v)
        (inferInstance : MeasurableSpace Bool)) ≤ MeasurableSpace.generateFrom C
      refine iSup_le fun v => ?_
      rintro _ ⟨B, hB, rfl⟩
      apply MeasurableSpace.measurableSet_generateFrom
      have hv : Measurable (fun ω : T.V → Bool => ω v) :=
        measurable_pi_apply v
      refine ⟨hv hB, {v}, ?_⟩
      intro ω η he
      change ω v ∈ B ↔ η v ∈ B
      rw [he v (Finset.mem_singleton_self v)]
    · exact MeasurableSpace.generateFrom_le fun _ h => h.1
  have hinter : ∀ A ∈ C, ∀ B ∈ C, A ∩ B ∈ C := by
    rintro A ⟨hA, S, hS⟩ B ⟨hB, U, hU⟩
    refine ⟨hA.inter hB, S ∪ U, ?_⟩
    intro ω η he
    exact and_congr
      (hS ω η fun v hv => he v (Finset.mem_union_left U hv))
      (hU ω η fun v hv => he v (Finset.mem_union_right S hv))
  have hpi : IsPiSystem C := by
    unfold IsPiSystem
    intros
    apply hinter <;> assumption
  have heq : ∀ A ∈ C, Measure.map (shiftConfig T a) T.critMeasure A =
      T.critMeasure A := by
    rintro A ⟨hA, S, hS⟩
    rw [Measure.map_apply hm hA]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact percMeasure_shift_eq T PeriodicTriangulation.halfParam a hS
  have huniv : Measure.map (shiftConfig T a) T.critMeasure Set.univ =
      T.critMeasure Set.univ := by
    rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
  refine ⟨hm, ?_⟩
  exact ext_of_generate_finite C hgen hpi heq huniv

/-- A measurable envelope of the target event suffices for arbitrary events. -/
private theorem shift_event_le (T : PeriodicTriangulation) (a : ℤ × ℤ)
    {A B : Set (T.V → Bool)} (h : A ⊆ shiftConfig T a ⁻¹' B) :
    T.critMeasure.real A ≤ T.critMeasure.real B := by
  letI : IsProbabilityMeasure T.critMeasure := FixedChart.prob T
  have hp := shiftConfig_preserves T a
  have hsub : A ⊆ shiftConfig T a ⁻¹' toMeasurable T.critMeasure B := by
    intro ω hω
    change shiftConfig T a ω ∈ toMeasurable T.critMeasure B
    exact subset_toMeasurable T.critMeasure B (h hω)
  calc
    T.critMeasure.real A ≤
        T.critMeasure.real (shiftConfig T a ⁻¹' toMeasurable T.critMeasure B) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ = T.critMeasure.real B := by
      unfold Measure.real
      rw [← Measure.map_apply hp.measurable (measurableSet_toMeasurable T.critMeasure B),
        hp.map_eq, measure_toMeasurable]

/-- Translate a walk, including every occurrence of a vertex in its support. -/
private theorem shift_walk (T : PeriodicTriangulation) (a : ℤ × ℤ)
    {v w : T.V} (q : T.G.Walk v w) :
    ∃ q' : T.G.Walk (T.shiftV (-a) v) (T.shiftV (-a) w),
      q'.support = q.support.map (T.shiftV (-a)) := by
  induction q with
  | nil =>
    refine ⟨Walk.nil, ?_⟩
    simp only [Walk.support_nil, List.map_cons, List.map_nil]
  | @cons u v w huv q ih =>
    obtain ⟨q', hq'⟩ := ih
    refine ⟨Walk.cons ((T.shiftV_adj (-a) u v).mpr huv) q', ?_⟩
    simp only [Walk.support_cons, List.map_cons, hq']

/-- Translation to the origin preserves the normal and both crossing radii. -/
theorem period_half (T : PeriodicTriangulation) (a : ℤ × ℤ) (n : ℂ) (r s : ℝ) :
    T.critMeasure.real (shiftedHalf T ((a.1 : ℂ)*T.v₁+(a.2 : ℂ)*T.v₂) n r s) ≤
      T.critMeasure.real (shiftedHalf T 0 n r s) := by
  have hpos (u : T.V) : T.pos (T.shiftV (-a) u) - 0 =
      T.pos u - ((a.1 : ℂ)*T.v₁+(a.2 : ℂ)*T.v₂) := by
    have h := T.shiftV_pos a (T.shiftV (-a) u)
    rw [T.shiftV_add_neg_cancel] at h
    rw [h]
    ring
  apply shift_event_le T a
  rintro ω ⟨S, hS, h⟩
  change shiftConfig T a ω ∈ shiftedHalf T 0 n r s
  refine ⟨fun i => T.shiftV (-a) '' S i, ?_, fun i => ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    have hvu : v = u := (T.shiftV_bijective (-a)).1 he
    subst v
    exact Set.disjoint_left.mp (hS hij) hu hv
  · obtain ⟨v, w, q, b, hv, hw, hq⟩ := h i
    obtain ⟨q', hq'⟩ := shift_walk T a q
    refine ⟨T.shiftV (-a) v, T.shiftV (-a) w, q', b, ?_, ?_, ?_⟩
    · rw [hpos]
      exact hv
    · rw [hpos]
      exact hw
    · intro x hx
      rw [hq'] at hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      obtain ⟨huS, huH, huC⟩ := hq u hu
      refine ⟨⟨u, huS, rfl⟩, ?_, ?_⟩
      · change 0 < inner ℝ n (T.pos (T.shiftV (-a) u) - 0)
        rw [hpos]
        exact huH
      · change ω (T.shiftV a (T.shiftV (-a) u)) = b
        rw [T.shiftV_add_neg_cancel]
        exact huC

end Collar
end
end FixedChart
