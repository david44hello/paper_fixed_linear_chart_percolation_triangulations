-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Chart

@[expose] public section

/-! # Positive determinant and identification of the three marginal laws
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts OAI.Cardy Set
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

/-- Test expectations, with no coupling between the three laws. -/
structure Expectations where
  chordal : JordanQuadrilateral → (Curve → ℝ) → ℝ
  loops : (Set Curve → ℝ) → ℝ
  quads : (Set Quad → ℝ) → ℝ

variable (T : PeriodicTriangulation)

/-- Use the increasing time changes, cyclic loop matching in the spherical
metric and quad topology of the third companion. Loop tests are invariant
under passage to distance zero, hence also on taking the closure. -/
def Converges (X : ℕ → T.V → ℂ) (E : Expectations) : Prop :=
  (∀ Q F, curveTest F → pathLimit T X Q F (E.chordal Q F)) ∧
  (∀ F, loopTest F →
    meanLimit T.critMeasure (fun n ω => F (loops T (X n) ω)) (E.loops F)) ∧
  (∀ F, quadTest F →
    meanLimit T.critMeasure (fun n ω => F (crossed T (X n) ω)) (E.quads F))

/-- The identification with chordal SLE(6), the full-plane nonsimple
loop process and continuum quad percolation is the reference case
in the scaling-limit conventions of III, Theorem 3.1. -/
def ReferenceLaws (E : Expectations) : Prop := Converges reference referenceMesh E

variable {T}

/-- Uniqueness for explorations uses an actual approximating sequence
and an actual exploration on it. -/
theorem path_unique {X : ℕ → T.V → ℂ} {Q : JordanQuadrilateral}
    {F : Curve → ℝ} {s t : ℝ} (hs : pathLimit T X Q F s) (ht : pathLimit T X Q F t) :
    s = t := by
  obtain ⟨D,hD⟩ := hs.1
  obtain ⟨γ,hγ⟩ := (hs.2 D hD).1
  exact tendsto_nhds_unique ((hs.2 D hD).2 γ hγ).2 ((ht.2 D hD).2 γ hγ).2

theorem identify {ε : ℕ → ℝ} {μ : ℕ → ℂ} {E : Expectations}
    (hm : Marginals T ε μ) (hr : ReferenceLaws E) :
    Converges T (embeddings T ε μ) E := by
  refine ⟨?_,?_,?_⟩
  · intro Q F hF
    obtain ⟨s,hs,hs'⟩ := hm.1 Q F hF
    exact path_unique hs' (hr.1 Q F hF) ▸ hs
  · intro F hF
    obtain ⟨s,hs,hs'⟩ := hm.2.1 F hF
    exact tendsto_nhds_unique hs'.2 (hr.2.1 F hF).2 ▸ hs
  · intro F hF
    obtain ⟨s,hs,hs'⟩ := hm.2.2 F hF
    exact tendsto_nhds_unique hs'.2 (hr.2.2 F hF).2 ▸ hs

/-- Every instance of the fixed-chart conclusion already determines
a set of reference expectations, simultaneously for all test functions. -/
theorem has_reference (hf : FixedLimit T) : ∃ E, ReferenceLaws E := by
  obtain ⟨_, ε, _, _, he, _⟩ := planeExample
  have hm := (hf.2.2.2.2.2.2 ε he).2
  unfold Marginals at hm
  dsimp only at hm
  obtain ⟨hp,hl,hq⟩ := hm
  choose! p hp using hp
  choose! l hl using hl
  choose! q hq using hq
  exact ⟨⟨p,l,q⟩,fun Q F hF => (hp Q F hF).2,fun F hF => (hl F hF).2,fun F hF => (hq F hF).2⟩

/-- Real-linear coordinates and orientation, in the basis (1,i). -/
def chartMap (z : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun := chart z
  map_add' := by intro x y; simp [chart]; ring
  map_smul' := by intro t x; simp [chart,Complex.real_smul]; ring

theorem chart_det (z : ℂ) : LinearMap.det (chartMap z) = 1 - ‖z‖^2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,chartMap,chart,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem chart_positive {z : ℂ} (h : ‖z‖ < 1) :
    0 < LinearMap.det (chartMap z) ∧ ∃ e : ℂ ≃L[ℝ] ℂ, ∀ x, e x = chart z x := by
  have hd : 0 < LinearMap.det (chartMap z) := by rw [chart_det]; exact inside_sq h
  exact ⟨hd,((chartMap z).equivOfDetNeZero hd.ne').toContinuousLinearEquiv,fun _ => rfl⟩

end
end FixedChart
