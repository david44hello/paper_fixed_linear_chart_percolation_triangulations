-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.ArmBounds
public import FixedChart.Induct
public import FixedChart.Second
public import FixedChart.Good

@[expose] public section

/-! # Absorption of the exceptional event in the second-moment recursion
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation}

/-- A rare event outside the inner disk whose complement admits
a deterministic finite cap list with bounded mean energies. -/
def GoodCover (T : PeriodicTriangulation) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (K m : ℕ) (R : ℝ), 0 < R ∧
    ∀ p : Patch T, p.d = T.dMax → R < p.R →
      ∃ (A : Set (T.V → Bool)) (U : Finset T.V) (n : ℕ)
        (B : Fin n → (T.V → Bool) → ℝ), n ≤ m ∧
        (∀ v ∈ U, p.R/3 < ‖T.pos v - p.x‖) ∧ DependsOnFinset A U ∧
        T.critMeasure.real A ≤ δ ∧
        (∀ ω ∉ A, Represents p K B ω) ∧ (∀ i, Integrable (B i) T.critMeasure) ∧
        (∀ i ω, 0 ≤ B i ω) ∧ (∀ i, (∫ ω, B i ω ∂T.critMeasure) ≤ 3 * budget p)

theorem base_moment (hc : VertexCovered T) (rsw : AllScalesRSWStatement T) (cover : GoodCover T) :
    Moment T 1 := by
  obtain ⟨m,hm,_,hgrid⟩ := Grid.exists_subdivision (ρ := 1/40) (by norm_num) (by norm_num)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨K,L,r,hr,H⟩ := cover (1/(2*m)) (by positivity)
  refine radius_induction hc rsw 1 le_rfl
    ⟨max r (4000*T.dMax), (K:ℝ)^2 * (L:ℝ) * 3 + 1,
      hr.trans_le (le_max_left _ _), by positivity, ?_⟩
  intro z hz
  let p := minimal z
  have hp : p.d = T.dMax := rfl
  have hR : p.R = z.R := rfl
  have hpos : 0 < p.R := by linarith [(max_lt_iff.mp hz).1]
  obtain ⟨c,hd,hw,_,hs,hi,_⟩ := hgrid T p (by linarith [(max_lt_iff.mp hz).2])
  have hdist (i) : ‖(c i).x - p.x‖ ≤ p.R/3 := by linarith [(hd i).2.2]
  have hrad (i) : (c i).R ≤ p.R/20 := by linarith [(hd i).2.1]
  refine ⟨m,c,fun i => by linarith [hrad i],hs.le,?_⟩
  obtain ⟨A,U,n,B,hn,hu,ha,hδ,hrep,hint,hb,hmean⟩ := H p hp (by linarith [(max_lt_iff.mp hz).1])
  have hdisj (i) : Disjoint U (frozen (c i)) := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hf
    have he := (frozen_mem hc _ _).mp hf
    rw [(hd i).1] at he
    have hmem := hi i (show T.pos v ∈ Metric.closedBall (c i).x ((c i).R + 3*p.d) by
      rwa [Metric.mem_closedBall, dist_eq_norm])
    rw [Metric.mem_ball, dist_eq_norm] at hmem
    exact (hu v hv).not_ge hmem.le
  have hsmall : (m : ℝ) * T.critMeasure.real A ≤ 1/2 := by
    apply (mul_le_mul_of_nonneg_left hδ hm'.le).trans
    field_simp
    <;> linarith
  have hgood := good_integral hc rsw ha hrep hint hb hmean
  have hstep := second_step hc rsw p c (fun i => (hd i).1) hdist hrad hw A ha hdisj hsmall hgood
  rw [pow_one]
  refine (moment_minimal hc rsw z 2).trans (hstep.trans ?_)
  apply add_le_add le_rfl
  have hcoef : (K : ℝ)^2 * (n:ℝ) * 3 ≤ (K:ℝ)^2 * (L:ℝ) * 3 + 1 := by
    apply le_add_of_le_of_nonneg _ zero_le_one
    gcongr
  exact mul_le_mul_of_nonneg_right hcoef (budget_nonneg p)

end
end FixedChart
