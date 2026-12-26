-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Arm
public import FixedChart.ArmLocal
public import FixedChart.Subdivide
public import FixedChart.Mesh
public import FixedChart.PatchGrid

@[expose] public section

/-! # Choice of the subdivision ratio using the one-arm exponent
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation}

/-- Enlarging the edge bound freezes more sites but preserves the weights. -/
def minimal (p : Patch T) : Patch T :=
  {p with d := T.dMax, edges := le_rfl, size := by linarith [p.edges, p.size]}

theorem max_minimal (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (p : Patch T) (ω : T.V → Bool) : localMax p ω ≤ localMax (minimal p) ω := by
  obtain ⟨η,hη,s,hl,hs⟩ := attained hc rsw p ω
  have h' : Extends (minimal p) ω η :=
    ⟨hη.1,fun v hv => hη.2 v (hv.trans (by
      dsimp only [minimal]
      linarith [p.edges]))⟩
  have h : localMax p ω ^ 2 ≤ localMax (minimal p) ω ^ 2 :=
    energy_le (minimal p) ⟨η,h',s,hl,hs⟩
  exact le_of_sq_le_sq h (Real.sqrt_nonneg _)

theorem moment_minimal (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (p : Patch T) (q : ℕ) :
    (∫ ω, localMax p ω ^ q ∂T.critMeasure) ≤
      (∫ ω, localMax (minimal p) ω ^ q ∂T.critMeasure) :=
  integral_mono (local_integrable hc p (· ^ q)) (local_integrable hc (minimal p) (· ^ q))
    (fun ω => pow_le_pow_left₀ (Real.sqrt_nonneg _) (max_minimal hc rsw p ω) q)

theorem arm_probability (p q : Patch T) (h₁ : 1 ≤ 2*q.R) (h₂ : 2*q.R < p.R/2)
    {C a : ℝ} (ha : ∀ c : Bool, ∀ {r R : ℝ}, 1 ≤ r → r ≤ R →
      alphaArm T PeriodicTriangulation.halfParam (fun _ : Fin 1 => c) r R ≤
        C * (r/R)^a) :
    T.critMeasure.real (armFlag p q) ≤ 2*C * (2*q.R/(p.R/2))^a := by
  have := prob T
  let B (c : Bool) (x : ℂ) := armEvent T (fun _ : Fin 1 => c) x (2*q.R) (p.R/2)
  have hB (c : Bool) : T.critMeasure.real (B c q.x) ≤ C * (2*q.R/(p.R/2))^a := by
    refine le_trans ?_ (ha c h₁ h₂.le)
    rw [alphaArm,ite_eq_right h₂.not_ge]
    refine le_ciSup (f := fun y => T.critMeasure.real (B c y)) ?_ q.x
    refine ⟨1, ?_⟩
    rintro _ ⟨x,rfl⟩
    change T.critMeasure.real (B c x) ≤ 1
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top T.critMeasure _)).trans_eq
      probReal_univ
  have hu : armFlag p q ⊆ B true q.x ∪ B false q.x := by
    rintro η ⟨c,h⟩
    cases c
    · exact Or.inr h
    · exact Or.inl h
  exact (measureReal_mono hu (measure_ne_top T.critMeasure _)).trans
    ((measureReal_union_le _ _).trans (by linarith [hB true,hB false]))

/-- The power coefficient multiplying the higher moment can be made
arbitrarily small before the number of squares is chosen. -/
theorem choose_ratio (rsw : AllScalesRSWStatement T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/20 ∧
    ∀ p q : Patch T, 1 ≤ ρ * p.R → q.R = ρ * p.R →
      T.critMeasure.real (armFlag p q) ≤ δ := by
  obtain ⟨a,C,ha,hC,harm⟩ := thm_prop_2_14_part1_one_arm_decay T rsw
  have ht : Tendsto (fun r : ℝ => 2*C * (4*r)^a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Continuous (fun r : ℝ => 2*C * (4*r)^a) :=
      continuous_const.mul ((continuous_const.mul continuous_id').rpow_const
        (fun _ => Or.inr ha.le))
    simpa [Real.zero_rpow ha.ne'] using h.continuousWithinAt
      (x := (0 : ℝ)) (s := Set.Ioi 0) |>.tendsto
  have hh : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1/20 ∧ 2*C * (4*r)^a < δ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/20)), ht.eventually (gt_mem_nhds hδ)]
      with r hpos hr hp
    exact ⟨hpos,hr,hp⟩
  obtain ⟨ρ,hρ,hsmall,hprob⟩ := hh.exists
  refine ⟨ρ,hρ,hsmall,?_⟩
  intro p q hr hq
  have hrp : 0 < p.R := by linarith [p.edges,p.size,T.dMax_pos]
  have hlt : 2*q.R < p.R/2 := by nlinarith
  refine (arm_probability p q (by linarith) hlt harm).trans ?_
  rw [show 2*q.R/(p.R/2) = 4*ρ by rw [hq]; field_simp; ring]
  exact hprob.le

theorem subdivide_flags (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (p : Patch T) {m : ℕ} (c : Fin m → Patch T) (ω : T.V → Bool)
    (hd : ∀ i, (c i).d = p.d)
    (hx : ∀ i, ‖(c i).x - p.x‖ ≤ p.R / 3)
    (hR : ∀ i, (c i).R ≤ p.R / 20)
    (hw : ∀ t, ∑ i, (c i).w t = p.w t) :
    localMax p ω ≤ ∑ i, if ω ∈ armFlag p (c i) then localMax (c i) ω else 0 := by
  apply subdivide hc rsw p c ω hd hx hR hw
  intro i η l he hl hne
  apply (arm_local hc p (c i) (hd i) (hx i) (hR i) η ω ?_).mp
  · exact parent_arm p (c i) (hd i) (hx i) (hR i) hl hne
  · intro v hv
    exact he.2 v ((frozen_mem hc p v).mp (Finset.mem_sdiff.mp hv).1)

end
end FixedChart
