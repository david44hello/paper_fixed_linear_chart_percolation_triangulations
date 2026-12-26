-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Finite

@[expose] public section

/-! # Attainment including every contributing rim
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation}

theorem rimSupport (p : Patch T) (η : T.V → Bool) :
    (Function.support (rimEnergy p η)).Finite := by
  by_contra hi
  obtain ⟨s,hs,hc⟩ := Set.Infinite.exists_subset_card_eq hi (p.w.support.card + 1)
  have h : s.card ≤ p.w.support.card := by
    apply contributing_card p η
    intro l hl hz
    exact hs hl (by simp [rimEnergy,hz])
  omega

theorem rimEnergy_mem (p : Patch T) {ω η : T.V → Bool} (hη : Extends p ω η) :
    (∑' l, rimEnergy p η l) ∈ energies p ω := by
  let s := (rimSupport p η).toFinset
  have hl : ∀ l ∈ s, Leaves p η l := by
    intro l h
    have hne : rimEnergy p η l ≠ 0 := (Set.Finite.mem_toFinset _).mp h
    by_contra hno
    exact hne (ite_eq_right hno)
  refine ⟨η,hη,s,hl,?_⟩
  rw [tsum_eq_sum (s := s) (fun l hn => ?_)]
  · exact Finset.sum_congr rfl fun l h => ite_eq_left (hl l h)
  · exact not_ne_iff.mp (fun hne => hn ((Set.Finite.mem_toFinset _).mpr hne))

theorem whole_maximum (p : Patch T) (ω : T.V → Bool)
    (h : localMax p ω ^ 2 ∈ energies p ω) : WholeMaximum p ω := by
  refine ⟨rimSupport p,?_,?_⟩
  · obtain ⟨η,he,s,hs,hm⟩ := h
    refine ⟨η,he,le_antisymm ?_ (energy_le p (rimEnergy_mem p he))⟩
    rw [hm]
    have hsum : Summable (rimEnergy p η) := summable_of_hasFiniteSupport (rimSupport p η)
    refine (Finset.sum_congr rfl (fun l hl => (ite_eq_left (hs l hl) :
      rimEnergy p η l = ‖weighted (T := T) p.w η l‖^2).symm)).le.trans ?_
    exact hsum.sum_le_tsum s fun l _ => by split <;> positivity
  · rintro v ⟨η,hη,rfl⟩
    exact energy_le p (rimEnergy_mem p hη)

end
end FixedChart
