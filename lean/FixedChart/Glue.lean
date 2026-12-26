-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.ArcIndex
public import FixedChart.PartitionFaces
public import FixedChart.Flux

@[expose] public section

/-! # Cancellation of the shared edges of the retained disk and the two fans
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open Block Chain
variable {T : PeriodicTriangulation} {p : Patch T} {B : Frontier p} {A : Diagram B}
  {C : Cap p} {x y : T.V} {D : DiskCells A} {P : List T.V} {g : Excursion B.D P}
  {i j : ℕ}

namespace Insertion

theorem external_flux (J : Insertion D C x y) (I : Sector B g)
    (hij : i < j) (hj : j ≤ I.len) (hi : I.atPos i = x) (he : I.atPos j = y)
    (f : C.sphere.V → C.sphere.V → ℤ) :
    (∑ k ∈ Finset.range I.len, triangle f (C.sphere.verts (J.strip (I.atPos k)))) +
    triangle f (C.sphere.verts (J.join true)) + triangle f (C.sphere.verts (J.join false)) =
      across (fun a b => f (C.up a) (C.up b)) I.atPos I.len +
        edge f (C.hub true) (C.up g.a) + edge f (C.up g.b) (C.hub true) := by
  let v (k : ℕ) := C.up (I.atPos k)
  let F (k : ℕ) := triangle f (C.sphere.verts (J.strip (I.atPos k)))
  have hsplit : (∑ k ∈ Finset.range I.len, F k) =
      (∑ k ∈ Finset.range i, F k) + (∑ k ∈ Finset.range (j-i), F (i+k)) +
        (∑ k ∈ Finset.range (I.len-j), F (j+k)) := by
    rw [← Finset.sum_range_add_sum_Ico F hj,← Finset.sum_range_add_sum_Ico F hij.le,
      Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  have h₁ : (∑ k ∈ Finset.range i, F k) =
      ∑ k ∈ Finset.range i, triangle f ![C.hub true,v (k+1),v k] := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk
    unfold F
    rw [strip_pos J I hij hj hi he (by omega), ite_eq_right (by omega : ¬(i ≤ k ∧ k < j))]
  have h₂ : (∑ k ∈ Finset.range (j-i), F (i+k)) =
      ∑ k ∈ Finset.range (j-i), triangle f ![C.hub false,v (i+k+1),v (i+k)] := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk
    unfold F
    rw [strip_pos J I hij hj hi he (by omega),ite_eq_left (by omega : i ≤ i+k ∧ i+k < j)]
  have h₃ : (∑ k ∈ Finset.range (I.len-j), F (j+k)) =
      ∑ k ∈ Finset.range (I.len-j), triangle f ![C.hub true,v (j+k+1),v (j+k)] := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.mp hk
    unfold F
    rw [strip_pos J I hij hj hi he (by omega),ite_eq_right (by omega : ¬(i ≤ j+k ∧ j+k < j))]
  have hA : I.atPos 0 = g.a := I.first
  have hB : I.atPos I.len = g.b := I.last
  rw [hsplit,h₁,h₂,h₃,J.left,J.right,← hi,← he,← hA,← hB]
  exact split_sum f v _ _ hij.le hj

theorem total_flux (J : Insertion D C x y) (P : List T.V) (g : Excursion B.D P) (hg : Deep g)
    (hij : i < j) (hj : j ≤ (A.regions P g hg).len)
    (hi : (A.regions P g hg).atPos i = x) (he : (A.regions P g hg).atPos j = y)
    (f : C.sphere.V → C.sphere.V → ℤ) :
    flux C.sphere (J.patch (A.regions P g hg)) f =
      walk (fun a b => f (C.up a) (C.up b)) g.w.support +
        edge f (C.hub true) (C.up g.a) + edge f (C.up g.b) (C.hub true) := by
  let I := A.regions P g hg
  let F := fun a b => f (C.up a) (C.up b)
  have hold : (∑ t ∈ D.old.filter (fun t => t ∈ I.side.cells), triangle f (C.sphere.verts (J.old t))) =
      walk F g.w.support - across F I.atPos I.len := by
    rw [← show (∑ t ∈ D.old.filter (fun t => t ∈ I.side.cells), triangle F (T.triVerts t)) =
      walk F g.w.support - across F I.atPos I.len from D.identity P g hg F]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [J.old_verts t (Finset.mem_filter.mp ht).1]
    rfl
  change flux C.sphere (J.patch I) f = _
  rw [flux,J.patch_sum I (fun t => triangle f (C.sphere.verts t))]
  rw [hold]
  have ho := J.external_flux I hij hj hi he f
  unfold F
  linear_combination ho

end Insertion

end
end FixedChart
