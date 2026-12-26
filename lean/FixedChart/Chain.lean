-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Splice

@[expose] public section

/-! # Oriented boundaries of finite sets of triangles
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Chain
open Block
open _root_.FixedChart.Count

variable {V : Type}

def across (f : V → V → ℤ) (v : ℕ → V) (n : ℕ) :=
  ∑ i ∈ Finset.range n, edge f (v i) (v (i+1))

def flux (S : FiniteSphericalTriangulation) (F : Finset S.F) (f : S.V → S.V → ℤ) :=
  ∑ t ∈ F, triangle f (S.verts t)

theorem edge_flip (f : V → V → ℤ) (u v : V) : edge f v u = -edge f u v := by
  unfold edge; abel

theorem triangle_edges (f : V → V → ℤ) (v : Fin 3 → V) :
    triangle f v = edge f (v 0) (v 2) + edge f (v 2) (v 1) + edge f (v 1) (v 0) := by
  rw [triangle,Fin.sum_univ_three]
  change edge f (v 2) (v 1) + edge f (v 0) (v 2) + edge f (v 1) (v 0) = _
  abel

/-- The fan over an oriented interval, above its right side, with a
fixed hub H. Each triangle is ordered H, next, current. -/
theorem tri_expansion (f : V → V → ℤ) (a b c : V) :
    triangle f ![a,b,c] = edge f a c + edge f c b + edge f b a :=
  triangle_edges f ![a,b,c]

theorem fan_sum (f : V → V → ℤ) (v : ℕ → V) (n : ℕ) (H : V) :
    (∑ i ∈ Finset.range n, triangle f ![H,v (i+1),v i]) =
      across f v n + edge f H (v 0) + edge f (v n) H := by
  unfold across
  induction n with
  | zero => simp [edge]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, tri_expansion]
    rw [edge_flip f H (v n)]
    ring

theorem across_split (f : V → V → ℤ) (v : ℕ → V) {n i : ℕ} (hi : i ≤ n) :
    across f v n = across f v i + across f (fun k => v (i+k)) (n-i) := by
  unfold across
  rw [← Finset.sum_range_add_sum_Ico _ hi, Finset.sum_Ico_eq_sum_range]
  simp [Nat.add_assoc]

/-- The two triangles across the hub edge cancel its two copies.
The only new unpaired sides are the end rays. -/
theorem split_sum (f : V → V → ℤ) (v : ℕ → V) (H W : V)
    {i j n : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    (∑ k ∈ Finset.range i, triangle f ![H,v (k+1),v k]) +
    (∑ k ∈ Finset.range (j-i), triangle f ![W,v (i+k+1),v (i+k)]) +
    (∑ k ∈ Finset.range (n-j), triangle f ![H,v (j+k+1),v (j+k)]) +
    triangle f ![H,W,v i] + triangle f ![H,v j,W] =
      across f v n + edge f H (v 0) + edge f (v n) H := by
  rw [fan_sum f v i H, across_split f v hj, across_split f v hij]
  have h₂ := fan_sum f (fun k => v (i+k)) (j-i) W
  have h₃ := fan_sum f (fun k => v (j+k)) (n-j) H
  simp only [← Nat.add_assoc, Nat.add_zero,Nat.add_sub_of_le hij,Nat.add_sub_of_le hj] at h₂ h₃
  rw [h₂,h₃,tri_expansion,tri_expansion]
  unfold edge
  ring

end Chain

end
end FixedChart
