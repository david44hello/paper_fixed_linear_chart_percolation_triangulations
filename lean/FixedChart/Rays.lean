-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Sweep
public import FixedChart.ArcIndex

@[expose] public section

/-! # The two sweeps adjacent to the hub edge
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open Block
variable {T : PeriodicTriangulation} {p : Patch T} {B : Frontier p} {A : Diagram B}
  {C : Cap p} {x y : T.V} {D : DiskCells A} {P : List T.V} {g : Excursion B.D P}

namespace Insertion
variable (J : Insertion D C x y) (I : Sector B g) {i j : ℕ}

def fwd (i k : ℕ) := if k = i then J.join true else J.strip (I.atPos k)
def rev (j k : ℕ) := if k = I.len - j then J.join false else J.strip (I.atPos (I.len - (k+1)))

theorem ray_front (hij : i < j) (hj : j ≤ I.len) (hi : I.atPos i = x) (he : I.atPos j = y)
    (k : ℕ) (hk : k ≤ i) :
    side C.sphere (C.hub true) (C.up (I.atPos k)) (J.fwd I i k) 1 := by
  rcases hk.eq_or_lt with rfl|h
  · rw [side,fwd,ite_eq_left rfl,J.left,hi]
    exact ⟨rfl,rfl⟩
  · rw [side,fwd,ite_eq_right h.ne,strip_pos J I hij hj hi he (h.trans_le (hij.le.trans hj)),
      ite_eq_right (by omega : ¬(i ≤ k ∧ k < j))]
    exact ⟨rfl,rfl⟩

theorem ray_back (hij : i < j) (hj : j ≤ I.len) (hi : I.atPos i = x) (he : I.atPos j = y)
    (k : ℕ) (hk : k ≤ I.len-j) :
    side C.sphere (C.up (I.atPos (I.len-k))) (C.hub true) (J.rev I j k) 2 := by
  rcases hk.eq_or_lt with h|h
  · subst k
    rw [side,rev,ite_eq_left rfl,J.right, Nat.sub_sub_self hj,he]
    exact ⟨rfl,rfl⟩
  · rw [side,rev,ite_eq_right h.ne,
      strip_pos J I hij hj hi he (show I.len - (k+1) < I.len by omega),
      ite_eq_right (by omega : ¬(i ≤ I.len-(k+1) ∧ I.len-(k+1) < j)),
      show I.len-(k+1)+1 = I.len-k by omega]
    exact ⟨rfl,rfl⟩

def sweeps_left (hij : i < j) (hj : j ≤ I.len) (hi : I.atPos i = x) (he : I.atPos j = y)
    {U : Set C.sphere.F} (hU : boundary C.sphere U (C.hub true) (C.up g.a)) :
    Sweep C.sphere (C.hub true) U (fun k => C.up (I.atPos k)) i J.mark.t true := by
  refine sweep_chain _ (J.fwd I i) true 1 2 J.mark.t ?_ ?_ (J.ray_front I hij hj hi he) ?_
  · simpa only [Sector.atPos,Nat.add_zero,I.first,↓reduceIte] using hU
  · simp [fwd,mark]
  · intro k hk
    change side C.sphere (C.up (I.atPos (k+1))) (C.hub true) (J.fwd I i k) 2
    rw [side,fwd,ite_eq_right hk.ne,
      strip_pos J I hij hj hi he (show k < I.len by omega),
      ite_eq_right (by omega : ¬(i ≤ k ∧ k < j))]
    exact ⟨rfl,rfl⟩

def sweeps_right (hij : i < j) (hj : j ≤ I.len) (hi : I.atPos i = x) (he : I.atPos j = y)
    {U : Set C.sphere.F} (hU : boundary C.sphere U (C.up g.b) (C.hub true)) :
    Sweep C.sphere (C.hub true) U (fun k => C.up (I.atPos (I.len-k))) (I.len-j)
      (C.sphere.oppSpoke (J.mark.t,J.mark.j)).1 false := by
  refine sweep_chain _ (J.rev I j) false 2 1 _ ?_ ?_ (J.ray_back I hij hj hi he) ?_
  · simpa only [Sector.atPos,Nat.sub_zero,I.last,Bool.false_eq_true,↓reduceIte] using hU
  · rw [J.mark_opp,rev,ite_eq_left rfl]
  · intro k hk
    change side C.sphere (C.hub true) (C.up (I.atPos (I.len-(k+1)))) (J.rev I j k) 1
    rw [side,rev,ite_eq_right hk.ne,
      strip_pos J I hij hj hi he (show I.len - (k+1) < I.len by omega),
      ite_eq_right (by omega : ¬(i ≤ I.len-(k+1) ∧ I.len-(k+1) < j))]
    exact ⟨rfl,rfl⟩

end Insertion

end
end FixedChart
