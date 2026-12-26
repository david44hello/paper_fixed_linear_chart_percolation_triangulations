-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Insertion

@[expose] public section

/-! # Faces of the selected right patch
Section 3, version 1. -/

set_option autoImplicit false

open PercolationRSW
open scoped Classical

namespace FixedChart
noncomputable section

open Chain Block

variable {T : PeriodicTriangulation} {p : Patch T} {B : Frontier p} {A : Diagram B}
  {C : Cap p} {x y : T.V} {D : DiskCells A} {P : List T.V} {g : Excursion B.D P}

theorem Insertion.patch_sum (J : Insertion D C x y) (I : Sector B g)
    (f : C.sphere.F → ℤ) :
    (∑ t ∈ J.patch I, f t) =
      (∑ t ∈ D.old.filter (fun t => t ∈ I.side.cells), f (J.old t)) +
      (∑ k ∈ Finset.range I.len, f (J.strip (I.atPos k))) +
      f (J.join true) + f (J.join false) := by
  let S := D.old.filter (fun t => t ∈ I.side.cells)
  let stripAt (k : ℕ) := J.strip (I.atPos k)
  have oldLabel (t : T.F) (ht : t ∈ S) :
      J.index (J.old t) = Sum.inl t :=
    J.old_id t (Finset.mem_filter.mp ht).1
  have stripLabel (k : ℕ) :
      J.index (stripAt k) = Sum.inr (Sum.inl (I.atPos k)) :=
    J.strip_id (I.atPos k) (B.at_mem (I.start + k))
  have oldInj : Set.InjOn J.old (S : Set T.F) := by
    intro t ht u hu he
    have h := congrArg J.index he
    rw [oldLabel t ht, oldLabel u hu] at h
    exact Sum.inl.inj h
  have stripInj : Set.InjOn stripAt (Finset.range I.len : Set ℕ) := by
    intro i hi j hj he
    have h := congrArg J.index he
    rw [stripLabel i, stripLabel j] at h
    exact cycleVertex_inj B.simple I.start
      (lt_trans (Finset.mem_range.mp hi) I.shortTurn)
      (lt_trans (Finset.mem_range.mp hj) I.shortTurn)
      (Sum.inl.inj (Sum.inr.inj h))
  have oldStrip : Disjoint (S.image J.old) ((Finset.range I.len).image stripAt) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨k, _, he⟩ := Finset.mem_image.mp hz'
    have h := congrArg J.index he
    rw [stripLabel k, oldLabel t ht] at h
    cases h
  have joinOutside (b : Bool) :
      J.join b ∉ S.image J.old ∪ (Finset.range I.len).image stripAt := by
    intro hz
    rcases Finset.mem_union.mp hz with ho | hs
    · obtain ⟨t, ht, he⟩ := Finset.mem_image.mp ho
      have h := congrArg J.index he
      rw [oldLabel t ht, J.join_id b] at h
      cases h
    · obtain ⟨k, _, he⟩ := Finset.mem_image.mp hs
      have h := congrArg J.index he
      rw [stripLabel k, J.join_id b] at h
      cases Sum.inr.inj h
  have joinsDisjoint :
      Disjoint (S.image J.old ∪ (Finset.range I.len).image stripAt)
        ({J.join true, J.join false} : Finset C.sphere.F) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact joinOutside true hz
    · exact joinOutside false hz
  have joinsNe : J.join true ≠ J.join false := by
    intro he
    have h := congrArg J.index he
    rw [J.join_id true, J.join_id false] at h
    cases Sum.inr.inj (Sum.inr.inj h)
  unfold Insertion.patch
  rw [Finset.sum_union joinsDisjoint, Finset.sum_union oldStrip,
    Finset.sum_image oldInj, Finset.sum_image stripInj,
    Finset.sum_pair joinsNe, ← add_assoc]

theorem Insertion.strip_mem (J : Insertion D C x y) (I : Sector B g)
    {k : ℕ} (hk : k < I.len) : J.strip (I.atPos k) ∈ J.patch I := by
  unfold Insertion.patch
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
    (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩))))

theorem Insertion.join_mem (J : Insertion D C x y) (I : Sector B g)
    (b : Bool) : J.join b ∈ J.patch I := by
  unfold Insertion.patch
  refine Finset.mem_union.mpr (Or.inr ?_)
  cases b <;> simp

end
end FixedChart
