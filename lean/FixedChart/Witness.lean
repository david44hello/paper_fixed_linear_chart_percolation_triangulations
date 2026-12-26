-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.FiniteWalls
public import FixedChart.StripExample
public import FixedChart.Positive

@[expose] public section

/-! # A long rim with nonzero mass in a single observed triangle
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

/-- Prescribe a three-row strip of arbitrary finite length and choose
an extension whose monochromatic clusters are all finite. -/
theorem strip_extension (rsw : AllScalesRSWStatement reference) (N : ℕ) :
    ∃ ω : reference.V → Bool, row N ω ∧ FiniteClusters reference ω := by
  let s : Finset reference.V :=
    ((Finset.range (N+2)).image (fun i : ℕ => (i : ℤ))) ×ˢ Finset.Icc (-1 : ℤ) 1
  let a : reference.V → Bool := fun v => decide ((v : ℤ × ℤ).2 ≤ 0)
  obtain ⟨ω,hω,hf⟩ := typical_prescription (typical reference_witness.1 rsw) s a
  refine ⟨ω,?_,hf⟩
  intro i hi j hj hj'
  apply hω
  have hx : (i : ℤ) ∈ (Finset.range (N+2)).image (fun k : ℕ => (k : ℤ)) := by
    rw [Finset.mem_image]
    exact ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩
  have hy : j ∈ Finset.Icc (-1 : ℤ) 1 := Finset.mem_Icc.mpr ⟨hj,hj'⟩
  change ((i : ℤ),j) ∈ (Finset.range (N+2)).image (fun k : ℕ => (k : ℤ)) ×ˢ Finset.Icc (-1 : ℤ) 1
  rw [Finset.mem_product]
  exact ⟨hx,hy⟩

/-- On the triangular lattice, put weight one on a single up triangle
and observe the maximum in a disk of radius one hundred edge bounds.
The indicated event has strictly positive probability under the RSW
and almost-sure rim inputs of I. -/
theorem positive_example (rsw : AllScalesRSWStatement reference) (h : TypicalRims reference) :
    ∃ p : Patch reference, budget p = 1 ∧
      0 < reference.critMeasure.real {ω | 1 ≤ localMax p ω} := by
  obtain ⟨N,hN⟩ := exists_nat_gt (201 * reference.dMax)
  obtain ⟨ω,hrow,hf⟩ := strip_extension rsw N
  obtain ⟨l,ha,hc,h₀,hn⟩ := two_tags N ω hrow (finite_walls hf)
  obtain ⟨c,P,hp,_⟩ := ((all_rims h).1 ω l ha).1 hc
  obtain ⟨i,_,hi⟩ := (plane_edge hp (up N) 2).mp hn
  refine ⟨atomPatch reference (up 0),unit_weight _,positive_cylinder reference_witness.1 hf ha h₀ ?_⟩
  refine ⟨c,P,hp,reference.triVerts (up N) (2+1),?_,?_⟩
  · rw [← hi]
    exact List.getElem_mem _
  have hzero : ‖reference.barycenter (up 0)‖ ≤ reference.dMax := by
    have ht := arm_vertex_barycenter_le reference (up 0) 0
    change ‖hexPos (0,0) - reference.barycenter (up 0)‖ ≤ reference.dMax at ht
    simpa [hexPos] using ht
  have hn' : ‖reference.pos (reference.triVerts (up N) (2+1))‖ = (N : ℝ) := by
    change ‖hexPos ((N : ℤ),0)‖ = _
    simp [hexPos]
  have htri := norm_le_norm_sub_add (reference.pos (reference.triVerts (up N) (2+1)))
    (reference.barycenter (up 0))
  change 2 * (100 * reference.dMax) <
    ‖reference.pos (reference.triVerts (up N) (2+1)) - reference.barycenter (up 0)‖
  linarith only [htri,hzero,hn',hN]

end
end FixedChart
