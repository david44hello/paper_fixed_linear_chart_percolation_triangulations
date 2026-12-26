-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Defs
public import CriticalCharts.Moments
public import CriticalCharts.TransportExample

@[expose] public section

/-! # A fixed-cutoff limit forces a unique stationary chart
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation}

/-- Use both limits on the cutoff-then-mesh filter. The mesh threshold
supplied by subtraction need not be uniform in the cutoff. -/
theorem zero_excess (sub : SubtractionStatement T) (ms : MeanSquare T)
    {ε : ℕ → ℝ} (he : Microscopic ε) {a b : ℂ} (ht : Transports T ε a b) :
    excess T (parameter a b) = 0 := by
  obtain ⟨f, hf, hm⟩ := positive_test
  have hsub := ((sub.2 (parameter a b) 0 3 (by norm_num) f hf).1.along he)
  have hzero : Tendsto (fun i : ℝ × ℕ => largeEnergy T (parameter a b) f i.1 (ε i.2))
      cutMesh (𝓝 0) := by
    refine tendsto_def.mpr fun s hs => eventually_curry_iff.mpr ?_
    filter_upwards [self_mem_nhdsWithin] with β hβ
    exact (ms ε he a b ht β hβ 0 3 (by norm_num) f hf) hs
  have : cutMesh.NeBot := by
    refine ⟨fun hbot => ?_⟩
    have hfalse : ∀ᶠ _ in cutMesh, False := by rw [hbot]; simp
    obtain ⟨_, hb⟩ := (eventually_curry_iff.mp hfalse).exists
    exact hb.exists.choose_spec
  exact (mul_eq_zero.mp (tendsto_nhds_unique hsub hzero)).resolve_right hm.ne'

theorem leading_pos (hx : ∀ z : ℂ, 0 ≤ excess T z) : 0 < T.Ap - theta T := by
  have hq : 0 ≤ T.Aq - theta T := by simpa [excess] using hx 0
  linarith [T.Ap_sub_Aq, show 0 < Real.sqrt 3 by positivity]

/-- The denominator is real. Conjugating the numerator would give
the wrong transformation for general embeddings. -/
theorem square_difference (hp : 0 < T.Ap - theta T) (z : ℂ) :
    excess T z = excess T (fixed T) + (T.Ap - theta T) * ‖z - fixed T‖ ^ 2 := by
  have hb : T.Apq + theta₂ T = -((T.Ap - theta T : ℝ) : ℂ) * fixed T := by
    have hn : ((T.Ap - theta T : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    unfold fixed
    field_simp
  unfold excess
  rw [hb]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem unique_zero (hx : ∀ z : ℂ, 0 ≤ excess T z) {z : ℂ} (hz : excess T z = 0) :
    z = fixed T := by
  have hp := leading_pos hx
  rw [square_difference hp] at hz
  by_contra hne
  have hpos := mul_pos hp (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))
  linarith [hx (fixed T)]

/-- Deduction of Theorem 1.1 from Proposition 6.1, using II, Theorem 3.9,
and III, Proposition 2.8, Lemma 2.12 and the compact family of charts.
The limits are the four separate statements of the fixed-chart case. -/
theorem chart_of_meanSquare (hc : VertexCovered T) (bulk : BulkTransportStatement T)
    (rig : RigidityStatement T) (sub : SubtractionStatement T)
    (charts : Charts T) (ms : MeanSquare T) : FixedLimit T := by
  have hp := leading_pos sub.1
  have unique : ∀ ε, Microscopic ε → ∀ a b, Transports T ε a b →
      parameter a b = fixed T :=
    fun _ he _ _ ht => unique_zero sub.1 (zero_excess sub ms he ht)
  obtain ⟨_, ε, _, _, he, _⟩ := planeExample
  obtain ⟨φ, a, b, hφ, ht⟩ := bulk hc ε he
  have he' : Microscopic (ε ∘ φ) :=
    ⟨fun _ => he.1 _, he.2.1.comp_monotone hφ.monotone, he.2.2.comp hφ.tendsto_atTop⟩
  have hid := unique _ he' _ _ ht
  have hw : ‖fixed T‖ < 1 := hid ▸ (rig _ he' a b ht).2.2.2.1
  have hzero : excess T (fixed T) = 0 := hid ▸ zero_excess sub ms he' ht
  have hn : normalized T (fixed T) = 0 := by rw [normalized, hzero, zero_div]
  have collapse := zero_of_charts charts
  obtain ⟨w, _, _, hcan, _⟩ := charts
  have heq : fixed T = w := by
    by_contra hne
    have hlt := hcan.2.2.2 _ hw hne
    have hnn : 0 ≤ normalized T w := div_nonneg (sub.1 w) (inside_sq hcan.1).le
    linarith
  subst w
  refine ⟨hp, hcan, hn, ?_, unique, collapse _ hcan hn⟩
  intro z
  rw [square_difference hp z, hzero, zero_add]

/-- On the triangular lattice there really is a transport sequence and
the explicit stationary formula picks zero from a nonconstant quadratic. -/
theorem reference_fixed :
    VertexCovered reference ∧ BulkTransportStatement reference ∧
    fixed reference = 0 ∧ Canonical reference (fixed reference) ∧
    0 < excess reference (1 / 2) := by
  have hx : ∀ z, 0 ≤ excess reference z := by
    intro z
    rw [reference_energy]
    positivity
  have hf : fixed reference = 0 := (unique_zero hx (z := 0) (by simp [reference_energy])).symm
  exact ⟨reference_witness.1, reference_bulk, hf, hf.symm ▸ reference_canonical,
    reference_witness.2.2.2.2⟩

end
end FixedChart
