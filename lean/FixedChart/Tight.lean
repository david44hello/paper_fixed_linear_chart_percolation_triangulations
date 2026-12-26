-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.PackingTail
public import FixedChart.Charge
public import FixedChart.Mean

@[expose] public section

/-! # Exponential tails in an annulus independent of the child samples
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace RingCount
variable {T : PeriodicTriangulation}

/-- A uniform two-color tail over all sufficiently large patches. -/
theorem count_tail (rsw : AllScalesRSWStatement T)
    (bk : ReimerInequality T PeriodicTriangulation.halfParam) (Δ : ℕ) :
    ∃ R C c : ℝ, 0 < R ∧ 0 < C ∧ 0 < c ∧ ∀ (p : Patch T), R ≤ p.R → ∀ n : ℕ,
      T.critMeasure.real {ω | n < count Δ p ω} ≤ C * Real.exp (-c * (n : ℝ)) := by
  have := prob T
  obtain ⟨r,a,hr,ha,hlt,h⟩ := packing_tail rsw bk
  let B (b : Bool) (p : {p : Patch T // r ≤ p.R}) := packing p.val b
  have hB (b : Bool) : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (p : {p : Patch T // r ≤ p.R}) (n : ℕ),
      T.critMeasure.real {ω | n < B b p ω} ≤ C * Real.exp (-c * (n : ℝ)) := by
    refine ⟨1,-Real.log a,one_pos,neg_pos.mpr (Real.log_neg ha hlt),?_⟩
    intro p n
    have hsub : {ω | n < B b p ω} ⊆ {ω | n ≤ packing p.val b ω} :=
      fun ω hn => le_of_lt (show n < packing p.val b ω from hn)
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((h _ p.property b n).trans ?_)
    rw [one_mul, neg_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos ha]
  obtain ⟨C,c,hC,hc,hb⟩ :=
    Count.twoColorBound_expTail_real T.critMeasure Δ (B true) (B false) (hB true) (hB false)
  exact ⟨r,C,c,hr,hC,hc,fun p hp n => hb ⟨p,hp⟩ n⟩

theorem count_small (rsw : AllScalesRSWStatement T)
    (bk : ReimerInequality T PeriodicTriangulation.halfParam) (Δ : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, ∃ R : ℝ, 0 < R ∧ ∀ p : Patch T, R ≤ p.R →
      T.critMeasure.real {ω | K < count Δ p ω} ≤ δ := by
  obtain ⟨r,C,c,hr,hC,hc,h⟩ := count_tail rsw bk Δ
  have ht : Tendsto (fun n : ℕ => C * Real.exp (-c * (n : ℝ))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ => c * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hc
    simpa only [mul_zero, Function.comp_def, neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlim).const_mul C
  obtain ⟨K,hK⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  exact ⟨K,r,hr,fun p hp => (h p hp K).trans hK.le⟩

theorem tight (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (bk : ReimerInequality T PeriodicTriangulation.halfParam) : Tight T := by
  have := prob T
  obtain ⟨Δ,slot,_,hi⟩ := degree_slots T
  intro δ hδ
  obtain ⟨K,r,hr,h⟩ := count_small rsw bk Δ hδ
  refine ⟨K,r,hr,fun p _ hp => ?_⟩
  apply (measure_mono (many_subset hc hi p K)).trans
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le).mpr (h p hp)

end RingCount

/-- The fixed chart and full sequence of marginal limits follow from
the fourth moment, given the specified inputs from I, II and III. -/
theorem limit_of_moment {T : PeriodicTriangulation} (hc : VertexCovered T)
    (rsw : AllScalesRSWStatement T) (bk : ReimerInequality T PeriodicTriangulation.halfParam)
    (hrim : ComponentRimsStatement T) (bessel : InfiniteVolumeBesselStatement T)
    (bulk : BulkTransportStatement T) (rig : RigidityStatement T) (sub : SubtractionStatement T)
    (charts : Charts T) (fourth : Moment T 2) : FixedLimit T :=
  limit_of_fourth hc rsw hrim bessel bulk rig sub charts (RingCount.tight hc rsw bk) fourth

end
end FixedChart
