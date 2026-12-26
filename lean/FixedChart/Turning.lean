-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Splitting

@[expose] public section

/-! # The two changes of fan along a cyclic boundary
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Splitting

variable {T : PeriodicTriangulation} {p : Patch T} {B : Frontier p} {x y : T.V}

theorem on_boundary (B : Frontier p) (k : ℕ) : B.atIndex k ∈ B.D.boundary :=
  (B.on _).mpr (List.getElem_mem _)

theorem index_shift {i j : ℕ} (h : B.atIndex i = B.atIndex j) (d : ℕ) :
    B.atIndex (i+d) = B.atIndex (j+d) := by
  unfold Frontier.atIndex cycleVertex at h ⊢
  have hm : i % B.cycle.length = j % B.cycle.length :=
    B.simple.2.1.getElem_inj_iff.mp h
  apply B.simple.2.1.getElem_inj_iff.mpr
  rw [Nat.add_mod i d B.cycle.length,Nat.add_mod j d B.cycle.length,hm]

theorem index_at (s : ℕ) (hx : x ∈ B.D.boundary) :
    ∃ d < B.cycle.length, B.atIndex (s+d) = x := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ((B.on x).mp hx)
  let n := B.cycle.length
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hi
  let k := s % n
  have hk : k < n := Nat.mod_lt s hn
  let d := if k ≤ i then i-k else n-k+i
  refine ⟨d,by unfold d; split <;> omega,?_⟩
  apply B.simple.2.1.getElem_inj_iff.mpr
  change (s+d)%n = i
  rw [← Nat.mod_add_mod]
  change (k+d)%n = i
  unfold d
  split
  · rw [show k+(i-k) = i by omega,Nat.mod_eq_of_lt hi]
  · rw [show k+(n-k+i) = n+i by omega,Nat.add_mod_left,Nat.mod_eq_of_lt hi]

theorem band {s n m : ℕ} (hn : n < B.cycle.length) (hm : m < B.cycle.length) :
    betweenCuts B (B.atIndex s) (B.atIndex (s+n)) (B.atIndex (s+m)) ↔ m < n := by
  constructor
  · rintro ⟨u,l,k,hl,hk,hu,hv,hw⟩
    rw [index_shift hu l] at hv
    rw [index_shift hu k] at hw
    have e := cycleVertex_inj B.simple s hl hn hv
    have e' := cycleVertex_inj B.simple s (hk.trans hl) hm hw
    omega
  · exact fun h => ⟨s,n,m,hn,h,rfl,rfl,rfl⟩

def paintFan (B : Frontier p) (x y z : T.V) : Bool :=
  if betweenCuts B x y z then false else true

theorem fan_turn (hx : x ∈ B.D.boundary) (hy : y ∈ B.D.boundary) (hne : x ≠ y) (k : ℕ) :
    let z := B.atIndex (k+1)
    let b := paintFan B x y (B.atIndex k)
    let c := paintFan B x y z
    (z = x ∧ b = true ∧ c = false) ∨ (z = y ∧ b = false ∧ c = true) ∨
    (z ≠ x ∧ z ≠ y ∧ b = c) := by
  obtain ⟨s,_,hs⟩ := index_at 0 hx
  obtain ⟨n,hn,hy'⟩ := index_at (0+s) hy
  obtain ⟨m,hm,he⟩ := index_at (0+s) (on_boundary B k)
  let i := 0+s
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by
    rintro rfl
    exact hne (hs.symm.trans hy'))
  let q := if m+1 < B.cycle.length then m+1 else 0
  have hq : q < B.cycle.length := by unfold q; split <;> omega
  have hq' : B.atIndex (i+q) = B.atIndex (k+1) := by
    rw [← index_shift he 1]
    change B.atIndex (i+q) = B.atIndex (i+m+1)
    unfold q
    split
    · rw [Nat.add_assoc i m 1]
    · rw [Nat.add_assoc i m 1,show m+1 = B.cycle.length by omega]
      apply B.simple.2.1.getElem_inj_iff.mpr
      exact (Nat.add_mod_right _ _).symm
  dsimp only
  rw [← hq',← he,← hs,← hy']
  have h0 : B.atIndex (i+q) = B.atIndex i ↔ q = 0 :=
    ⟨fun h => cycleVertex_inj B.simple i hq (by omega : 0 < B.cycle.length) h,
      fun h => by rw [h,Nat.add_zero]⟩
  have h1 : B.atIndex (i+q) = B.atIndex (i+n) ↔ q = n :=
    ⟨cycleVertex_inj B.simple i hq hn,fun h => by rw [h]⟩
  change (B.atIndex (i+q) = B.atIndex i ∧ _ ∧ _) ∨
    (B.atIndex (i+q) = B.atIndex (i+n) ∧ _ ∧ _) ∨
    (B.atIndex (i+q) ≠ B.atIndex i ∧ B.atIndex (i+q) ≠ B.atIndex (i+n) ∧ _)
  have hb (r : ℕ) (hr : r < B.cycle.length) :
      paintFan B (B.atIndex i) (B.atIndex (i+n)) (B.atIndex (i+r)) =
        (if r < n then false else true) := by
    simp only [paintFan,band (s := i) hn hr]
  rw [hb m hm,hb q hq]
  simp only [ne_eq,h0,h1]
  have hqcase : (q = m+1 ∧ m+1 < B.cycle.length) ∨
      (q = 0 ∧ m+1 = B.cycle.length) := by unfold q; split <;> omega
  split_ifs <;> simp <;> omega

end Splitting
end
end FixedChart
