-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Insertion

@[expose] public section

/-! # Cyclic cuts in sector coordinates
Version 1. -/

set_option autoImplicit false

open PercolationRSW
open scoped Classical

namespace FixedChart
noncomputable section

open Chain Block

variable {T : PeriodicTriangulation} {p : Patch T} {B : Frontier p}
  {A : Diagram B} {C : Cap p} {x y : T.V} {D : DiskCells A}
  {P : List T.V} {g : Excursion B.D P}

/-- Equal starting vertices give equal vertices at every common offset. -/
private theorem atIndex_add_eq {s t : ℕ} (h : B.atIndex s = B.atIndex t)
    (d : ℕ) : B.atIndex (s + d) = B.atIndex (t + d) := by
  unfold Frontier.atIndex cycleVertex at h ⊢
  have hm : s % B.cycle.length = t % B.cycle.length :=
    B.simple.2.1.getElem_inj_iff.mp h
  apply B.simple.2.1.getElem_inj_iff.mpr
  change (s + d) % B.cycle.length = (t + d) % B.cycle.length
  rw [Nat.add_mod s d B.cycle.length, Nat.add_mod t d B.cycle.length, hm]

/-- On a sector shorter than one turn, the cyclic interval of edge starts
is the half-open interval of sector positions. -/
theorem cuts_iff (I : Sector B g) {i j k : ℕ} (hij : i < j)
    (hj : j ≤ I.len) (hk : k < I.len) :
    betweenCuts B (I.atPos i) (I.atPos j) (I.atPos k) ↔ i ≤ k ∧ k < j := by
  have hturn := I.shortTurn
  unfold Sector.atPos
  have offset (a : ℕ) (ha : i ≤ a) :
      B.atIndex (I.start + i + (a - i)) = B.atIndex (I.start + a) := by
    rw [Nat.add_assoc, Nat.add_sub_of_le ha]
  constructor
  · rintro ⟨s, n, m, hn, hm, hs, he, hz⟩
    rw [atIndex_add_eq hs n, ← offset j hij.le] at he
    have hlen : n = j - i :=
      cycleVertex_inj B.simple (I.start + i) hn (by omega) he
    rw [atIndex_add_eq hs m, Nat.add_assoc] at hz
    have hpos : i + m = k :=
      cycleVertex_inj B.simple I.start (by omega) (by omega) hz
    omega
  · rintro ⟨hik, hkj⟩
    exact ⟨I.start + i, j - i, k - i, by omega, by omega, rfl,
      offset j hij.le, offset k hik⟩

/-- The oriented strip triangle at a sector position uses the false hub
exactly on the interval from the first cut to the second. -/
theorem strip_pos (J : Insertion D C x y) (I : Sector B g) {i j k : ℕ}
    (hij : i < j) (hj : j ≤ I.len) (hi : I.atPos i = x)
    (he : I.atPos j = y) (hk : k < I.len) :
    C.sphere.verts (J.strip (I.atPos k)) =
      ![C.hub (if i ≤ k ∧ k < j then false else true),
        C.up (I.atPos (k + 1)), C.up (I.atPos k)] := by
  have hcuts := cuts_iff I hij hj hk
  rw [hi, he] at hcuts
  unfold Sector.atPos at hcuts ⊢
  rw [J.strip_verts, Nat.add_assoc]
  by_cases h : i ≤ k ∧ k < j
  · rw [ite_eq_left (hcuts.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hcuts.mp h), ite_eq_right h]

end
end FixedChart
