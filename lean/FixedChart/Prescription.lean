-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Finite
public import FixedChart.OppositeBank
public import FixedChart.RimSupport

@[expose] public section

/-! # Local colors transfer the almost-sure finite-wall facts
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation}

theorem typical_prescription {P : (T.V → Bool) → Prop} (h : ∀ᵐ η ∂T.critMeasure, P η)
    (s : Finset T.V) (ω : T.V → Bool) : ∃ η, (∀ v ∈ s, η v = ω v) ∧ P η := by
  by_contra hno
  have hz : T.critMeasure {η | ∀ v ∈ s, η v = ω v} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp h)
    intro η hη hp
    exact hno ⟨η,hη,hp⟩
  have hp := cylinder_pos (T := T) s ω
  simp [Measure.real,hz] at hp

/-- A particular finite wall and its tags survive the prescription.
Connectivity of the opposite bank is proved on that wall itself. -/
theorem all_rims (h : TypicalRims T) : ComponentRimsStatement T := by
  refine ⟨?_,fun _ _ _ _ _ _ hl hk => same_rim_label hl hk⟩
  intro ω l hl
  obtain ⟨s,hs⟩ := rim_support hl
  obtain ⟨η,he,hη⟩ := typical_prescription h s ω
  obtain ⟨ha,hr,hv⟩ := hs η he
  obtain ⟨hex,hz⟩ := hη l ha
  have hz' := hv.symm.trans hz
  refine ⟨?_,fun _ _ hP => ⟨facing_bank hP,hz'⟩,hz'⟩
  intro ht
  obtain ⟨c,P,hP,unique⟩ := hex ht
  exact ⟨c,P,(hr c P).mp hP,fun d Q hQ => unique d Q ((hr d Q).mpr hQ)⟩

end
end FixedChart
