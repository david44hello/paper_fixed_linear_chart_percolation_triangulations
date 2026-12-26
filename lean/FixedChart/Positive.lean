-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Prescription
public import FixedChart.Locality

@[expose] public section

/-! # A nonzero maximal functional on the triangular lattice
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation}

/-- Unit mass on one triangle. -/
def atomPatch (T : PeriodicTriangulation) (t : T.F) : Patch T where
  d := T.dMax
  x := T.barycenter t
  R := 100 * T.dMax
  w := Finsupp.single t 1
  edges := le_rfl
  size := le_rfl
  inside := by
    intro u hu
    have hut : u = t := by simpa using hu
    subst u
    simp only [sub_self, norm_zero]
    have := T.dMax_pos
    positivity

theorem unit_weight (t : T.F) : budget (atomPatch T t) = 1 := by
  simp [budget,atomPatch]

theorem norm_tag {t : T.F} {ω : T.V → Bool} {l : T.Label} {j : Fin 3}
    (ha : T.IsActiveLabel ω l) (h : planeBit T l t j) : ‖T.Zval ω l t‖ = 1 := by
  let A := Finset.univ.filter fun i : Fin 3 => T.dualEdgeOfSpoke (t,i) ∈ l.1
  have ha' : A.Nonempty := by
    obtain ⟨i,hi⟩ := h.1
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hc : A.card = 2 := (ha.1.2.2.1 t).resolve_left (Finset.card_ne_zero.mpr ha')
  have he : A = Finset.univ.erase j := by
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ i⟩
      rintro rfl
      exact h.2.1 (Finset.mem_filter.mp hi).2
    · rw [hc,Finset.card_erase_of_mem (Finset.mem_univ j)]; decide
  unfold PeriodicTriangulation.Zval
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left ⟨ha,h.2⟩,mul_one,norm_pow,omega3_norm,one_pow]
  · intro i hi hne
    have hm : i ∈ A := he.symm ▸ Finset.mem_erase.mpr ⟨hne,hi⟩
    have H := (Finset.mem_filter.mp hm).2
    simp [H]
  · simp

/-- A unit tag on a long rim forces a positive value on the whole
cylinder of samples that agree with this extension. -/
theorem positive_cylinder (hc : VertexCovered T) {t : T.F} {η : T.V → Bool}
    {l : T.Label} {j : Fin 3} (hf : FiniteClusters T η) (ha : T.IsActiveLabel η l)
    (h : planeBit T l t j) (hl : Leaves (atomPatch T t) η l) :
    0 < T.critMeasure.real {ω | 1 ≤ localMax (atomPatch T t) ω} := by
  let p := atomPatch T t
  have hm : 1 ∈ energies p η := by
    refine ⟨η,⟨hf,fun _ _ => rfl⟩,{l},by simpa using hl,?_⟩
    simp [p,atomPatch,weighted,norm_tag ha h]
  have hb : 1 ≤ localMax p η := by
    have h' := energy_le p hm
    have hnn : 0 ≤ localMax p η := Real.sqrt_nonneg _
    nlinarith
  have := prob T
  refine (cylinder_pos (T := T) (frozen p) η).trans_le (measureReal_mono ?_)
  intro ω hw
  change 1 ≤ localMax p ω
  rw [local_eq hc p ω η hw]
  exact hb

end
end FixedChart
