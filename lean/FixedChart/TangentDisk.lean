-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Failures
public import CriticalCharts.Cell

@[expose] public section

/-! # From tangent disks to half-planes with lattice centers
Version 1. -/

set_option autoImplicit false

open PercolationRSW

namespace FixedChart
noncomputable section
namespace Collar

/-- Three disjoint monochromatic paths in the open half-plane through
`z` with inward normal `n`. -/
def half (T : PeriodicTriangulation) (z n : ℂ) (r s : ℝ) :=
  triple T {u | 0 < inner ℝ n (T.pos u - z)} z r s

/-- Flooring the lattice coordinates leaves a displacement in the
fundamental parallelogram, of norm at most `dLambda`. -/
private theorem near_period (T : PeriodicTriangulation) (p : ℂ) :
    ∃ a : ℤ × ℤ,
      ‖p - ((a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂)‖ ≤ T.dLambda := by
  obtain ⟨a, ha, _⟩ := CriticalCharts.cell_tiles T p
  obtain ⟨u, hu, v, hv, he⟩ := ha
  have hmul (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) (w : ℂ) :
      ‖(t : ℂ) * w‖ ≤ ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2.le
  refine ⟨a, ?_⟩
  have hsplit : p - ((a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂) =
      (u : ℂ) * T.v₁ + (v : ℂ) * T.v₂ := by
    rw [← he]
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans
    (add_le_add (hmul u hu T.v₁) (hmul v hv T.v₂))

/-- A unit vector attaining the norm in the real inner product.
At zero any unit vector suffices. -/
private theorem inward_normal (v : ℂ) :
    ∃ n : ℂ, ‖n‖ = 1 ∧ inner ℝ n v = ‖v‖ := by
  by_cases hv : v = 0
  · exact ⟨1, norm_one, by simp [hv]⟩
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hpos).le,
      inv_mul_cancel₀ hpos.ne']
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two,
      ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

/-- Move the tangent point outward by twice the lattice diameter and
round to a period. The resulting open half-plane contains the disk,
and the displacement of the center is at most three lattice diameters. -/
theorem disk_to_half (T : PeriodicTriangulation) (x y : ℂ) {r s : ℝ}
    (hr : 10 * T.dLambda ≤ r) (hrs : 4 * r ≤ s) :
    ∃ (a : ℤ × ℤ) (n : ℂ), ‖n‖ = 1 ∧
      tangent T x r s y ⊆
        half T ((a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂) n (2 * r) (s / 2) := by
  obtain ⟨n, hn, hx⟩ := inward_normal (x - y)
  rw [norm_sub_rev] at hx
  let p := y - (2 * T.dLambda) • n
  obtain ⟨a, ha⟩ := near_period T p
  let z := (a.1 : ℂ) * T.v₁ + (a.2 : ℂ) * T.v₂
  change ‖p - z‖ ≤ T.dLambda at ha
  have hd : 0 ≤ T.dLambda := (norm_nonneg _).trans ha
  have hsplit : y - z = (2 * T.dLambda) • n + (p - z) := by
    unfold p
    abel
  have hnear : ‖y - z‖ ≤ 3 * T.dLambda := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * T.dLambda),
      hn, mul_one]
    linarith only [ha]
  have hproj (w : ℂ) : -‖w‖ ≤ inner ℝ n w := by
    have h := abs_real_inner_le_norm n w
    rw [hn, one_mul] at h
    exact (abs_le.mp h).1
  have hy : 0 ≤ inner ℝ n (y - z) := by
    rw [hsplit, inner_add_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hn, one_pow, mul_one]
    linarith only [hproj (p - z), ha, hd]
  have hinside (u : ℂ) (hu : ‖u - x‖ < ‖y - x‖) :
      0 < inner ℝ n (u - z) := by
    have he : u - z = (u - x) + (x - y) + (y - z) := by abel
    rw [he, inner_add_right, inner_add_right, hx]
    linarith only [hproj (u - x), hu, hy]
  refine ⟨a, n, hn, ?_⟩
  change tangent T x r s y ⊆ half T z n (2 * r) (s / 2)
  rintro ω ⟨S, hS, h⟩
  refine ⟨S, hS, fun i => ?_⟩
  obtain ⟨v, w, q, b, hv, hw, hq⟩ := h i
  refine ⟨v, w, q, b, ?_, ?_, fun u hu => ?_⟩
  · have htri := dist_triangle (T.pos v) y z
    simp only [dist_eq_norm] at htri
    linarith only [htri, hv, hnear, hr, hd]
  · have htri := dist_triangle (T.pos w) z y
    rw [dist_comm z y] at htri
    simp only [dist_eq_norm] at htri
    linarith only [htri, hw, hnear, hr, hrs, hd]
  · obtain ⟨huS, hud, hcol⟩ := hq u hu
    exact ⟨huS, hinside (T.pos u) hud, hcol⟩

end Collar

end
end FixedChart
