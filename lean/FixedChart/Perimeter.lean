-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Cut
public import FixedChart.Collar
public import CriticalCharts.Cell
public import PercolationRSW.PlanarGeometry
public import PercolationRSW.HarrisFKG

@[expose] public section

/-! # Uniform vertex counts and the deterministic boundary shell
Version 1. -/

set_option autoImplicit false

open BulkTransport PercolationRSW
open scoped Classical

namespace FixedChart
noncomputable section

/-- At any fixed radius the number of vertices in a closed ball is
uniformly bounded over its center. Translate the center into a fundamental
parallelogram and inject the vertices into a fixed ball about zero. -/
theorem ball_vertex_count {T : PeriodicTriangulation} (hc : VertexCovered T)
    (r : ℝ) :
    ∃ N : ℕ, 0 < N ∧ ∀ x : ℂ, (T.ballVertsFinset x r).card ≤ N := by
  let B := T.ballVertsFinset 0 (r + T.dLambda)
  refine ⟨B.card + 1, Nat.succ_pos _, ?_⟩
  intro x
  obtain ⟨a, ha, _⟩ := CriticalCharts.cell_tiles T x
  obtain ⟨s, hs, t, ht, he⟩ := ha
  have hmul (u : ℝ) (hu : u ∈ Set.Ico (0 : ℝ) 1) (w : ℂ) :
      ‖(u : ℂ) * w‖ ≤ ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hu.2.le
  have hcell : ‖x - (a.1 : ℂ) * T.v₁ - (a.2 : ℂ) * T.v₂‖ ≤
      T.dLambda := by
    rw [he]
    exact (norm_add_le _ _).trans
      (add_le_add (hmul s hs T.v₁) (hmul t ht T.v₂))
  have hinj : Function.Injective (T.shiftV (-a)) :=
    (T.shiftV_bijective (-a)).1
  refine le_trans ?_ (Nat.le_succ B.card)
  refine Finset.card_le_card_of_injOn (T.shiftV (-a)) ?_ hinj.injOn
  intro v hv
  have hdist : ‖T.pos v - x‖ ≤ r := by
    change v ∈ T.ballVertsFinset x r at hv
    unfold PeriodicTriangulation.ballVertsFinset at hv
    exact (Finset.mem_filter.mp hv).2
  obtain ⟨f, j, hj⟩ := hc (T.shiftV (-a) v)
  change T.shiftV (-a) v ∈ T.ballVertsFinset 0 (r + T.dLambda)
  refine T.mem_ballVertsFinset_of_triVert _ _ hj ?_
  have hpos := T.shiftV_pos a (T.shiftV (-a) v)
  rw [T.shiftV_add_neg_cancel] at hpos
  have hsplit : T.pos (T.shiftV (-a) v) - 0 =
      (T.pos v - x) + (x - (a.1 : ℂ) * T.v₁ - (a.2 : ℂ) * T.v₂) := by
    rw [hpos]
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add hdist hcell)

/-- The boundary lies in a shell of bounded width. A circle net covers
this shell by linearly many balls of fixed radius, each containing a
uniformly bounded number of vertices. -/
theorem shell_count {T : PeriodicTriangulation} (hc : VertexCovered T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Patch T), p.d = T.dMax → 400*T.dMax < p.R →
      ∀ (D : FixedChart.Disk p) (U : Finset T.V),
        (∀ v ∈ U, v ∈ D.boundary) → (U.card : ℝ) ≤ C * p.R := by
  have hd := T.dMax_pos
  obtain ⟨N, hN, hball⟩ := ball_vertex_count hc (400 * T.dMax)
  refine ⟨10 * (N : ℝ) / (200 * T.dMax), by positivity, ?_⟩
  intro p hp hlarge D U hU
  have hR : 0 < p.R := by linarith only [hd, hlarge]
  let δ := 200 * T.dMax / p.R
  have hδ : 0 < δ := by
    unfold δ
    positivity
  have hδ₁ : δ < 1 := by
    unfold δ
    rw [div_lt_iff₀ hR]
    linarith only [hd, hlarge]
  have hδR : δ * p.R = 200 * T.dMax :=
    div_mul_cancel₀ _ hR.ne'
  have hmesh : p.d < δ * p.R / 100 := by
    rw [hp, hδR]
    linarith only [hd]
  obtain ⟨s, hs, _, hcover⟩ := Collar.circle_net p.x hδ hδ₁ hmesh
  have hr : 2 * δ * p.R = 400 * T.dMax := by
    rw [mul_assoc, hδR]
    ring
  let balls : ℂ → Finset T.V :=
    fun y => T.ballVertsFinset y (400 * T.dMax)
  have hsub : U ⊆ s.biUnion balls := by
    intro v hv
    have hb := hU v hv
    obtain ⟨y, hy, hvy⟩ := hcover (T.pos v) (D.far hb)
      (D.outer v (Or.inr hb))
    rw [hr] at hvy
    obtain ⟨f, j, hj⟩ := hc v
    exact Finset.mem_biUnion.mpr
      ⟨y, hy, T.mem_ballVertsFinset_of_triVert y (400 * T.dMax) hj hvy⟩
  have hcard : U.card ≤ s.card * N := by
    calc
      U.card ≤ (s.biUnion balls).card := Finset.card_le_card hsub
      _ ≤ ∑ y ∈ s, (balls y).card := by
        apply Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ s, N := Finset.sum_le_sum fun y _ => hball y
      _ = s.card * N := by rw [Finset.sum_const, smul_eq_mul]
  calc
    (U.card : ℝ) ≤ (s.card : ℝ) * (N : ℝ) := by exact_mod_cast hcard
    _ ≤ (10 / δ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg N)
    _ = 10 * (N : ℝ) / (200 * T.dMax) * p.R := by
      unfold δ
      field_simp [hd.ne', hR.ne'] <;> ring

end
end FixedChart
