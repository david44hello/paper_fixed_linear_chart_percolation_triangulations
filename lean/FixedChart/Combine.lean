-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import Mathlib
public import FixedChart.Defs
public import FixedChart.Compare
public import FixedChart.Partition
public import CriticalCharts.CutoffFinite

@[expose] public section

/-! # Recombination of localized tests for Proposition 6.1
Version 1. -/

set_option autoImplicit false

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

def LocalMean (T : PeriodicTriangulation) : Prop :=
  ∀ ε, Microscopic ε → ∀ a b, Transports T ε a b →
    ∀ β : ℝ, 0 < β → ∀ x s, 0 < s → 100*s < β → ∀ g, IsTest x s g →
      Tendsto (fun n => largeEnergy T (parameter a b) g β (ε n)) atTop (𝓝 0)

section

variable {T : PeriodicTriangulation} {n : ℕ}
  {f : ℂ → ℝ} {g : Fin n → ℂ → ℝ}

/-- For an active label both fields are sums over the same finite set
of tagged faces. The cutoff is independent of the test. -/
private theorem cutQ_partition (hsum : ∀ z, f z = ∑ i, g i z)
    (μ : ℂ) (β ε : ℝ) (ω : T.V → Bool) (l : T.Label) :
    cutQ T μ f β ε ω l = ∑ i, cutQ T μ (g i) β ε ω l := by
  by_cases ha : T.IsActiveLabel ω l ∧ large T ε β l
  · have hs (t : T.F) : sample T ε f t = ∑ i, sample T ε (g i) t := by
      simp only [sample, hsum, Complex.ofReal_sum]
    have hz (t : T.F) (ht : t ∉ faces T l) : T.Zval ω l t = 0 :=
      zero_untagged ha.1 ht
    let w (t : T.F) : ℂ := (ε : ℂ) *
      (qCoeff (T.triPos t) + μ * conj (pCoeff (T.triPos t))) * conj (T.Zval ω l t)
    have expand (u : ℂ → ℝ) :
        fieldQ T ε μ u ω l = ∑ t ∈ faces T l, sample T ε u t * w t := by
      change (ε : ℂ) * (T.QfieldInf (sample T ε u) ω l +
        μ * conj (T.UfieldInf (sample T ε u) ω l)) = _
      rw [PeriodicTriangulation.QfieldInf, PeriodicTriangulation.UfieldInf,
        tsum_eq_sum (s := faces T l) (fun t ht => by
          simp only [hz t ht, map_zero, mul_zero]),
        tsum_eq_sum (s := faces T l) (fun t ht => by
          simp only [hz t ht, mul_zero]),
        map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [w, sample, map_mul, Complex.conj_ofReal]
      ring
    simp only [cutQ, ite_eq_left ha, expand]
    simp only [hs, Finset.sum_mul]
    exact Finset.sum_comm
  · simp [cutQ, ha]

private theorem norm_sq_fin_sum (z : Fin n → ℂ) :
    ‖∑ i, z i‖ ^ 2 ≤ (n : ℝ) * ∑ i, ‖z i‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ z) 2).trans ?_
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1 : ℝ)) (fun i => ‖z i‖)

variable {μ : ℂ} {β ε : ℝ}

/-- Apply Cauchy--Schwarz on each label and compare finite partial
sums before passing to the full energy. -/
private theorem energy_partition_le (hsum : ∀ z, f z = ∑ i, g i z)
    {ω : T.V → Bool}
    (hf : Summable (fun l => ‖cutQ T μ f β ε ω l‖ ^ 2))
    (hg : ∀ i, Summable (fun l => ‖cutQ T μ (g i) β ε ω l‖ ^ 2)) :
    energy T μ f β ε ω ≤ (n : ℝ) * ∑ i, energy T μ (g i) β ε ω := by
  have hlim : Tendsto
      (fun S : Finset T.Label => ∑ l ∈ S, ‖cutQ T μ f β ε ω l‖ ^ 2)
      atTop (𝓝 (energy T μ f β ε ω)) := hf.hasSum
  refine le_of_tendsto hlim (Eventually.of_forall fun S => ?_)
  calc
    (∑ l ∈ S, ‖cutQ T μ f β ε ω l‖ ^ 2)
        ≤ ∑ l ∈ S, (n : ℝ) * ∑ i, ‖cutQ T μ (g i) β ε ω l‖ ^ 2 := by
      refine Finset.sum_le_sum fun l _ => ?_
      rw [cutQ_partition (T := T) hsum μ β ε ω l]
      exact norm_sq_fin_sum (fun i => cutQ T μ (g i) β ε ω l)
    _ = (n : ℝ) * ∑ i, ∑ l ∈ S, ‖cutQ T μ (g i) β ε ω l‖ ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (n : ℝ) * ∑ i, energy T μ (g i) β ε ω := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (Nat.cast_nonneg n)
      intro i _
      exact (hg i).sum_le_tsum S fun _ _ => sq_nonneg _

/-- Integrate the finite partition estimate using the cutoff moments
of the original test and all its pieces. -/
private theorem largeEnergy_partition_le (hsum : ∀ z, f z = ∑ i, g i z)
    (hf : FiniteMoments T μ f β ε)
    (hg : ∀ i, FiniteMoments T μ (g i) β ε) :
    largeEnergy T μ f β ε ≤ (n : ℝ) * ∑ i, largeEnergy T μ (g i) β ε := by
  have hI (S : Finset (Fin n)) :
      Integrable (fun ω => ∑ i ∈ S, energy T μ (g i) β ε ω) T.critMeasure ∧
      (∫ ω, (∑ i ∈ S, energy T μ (g i) β ε ω) ∂T.critMeasure) =
        ∑ i ∈ S, largeEnergy T μ (g i) β ε := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨integrable_zero _ _ _, by rw [integral_zero]⟩
    | @insert i S hi ih =>
      have hi' : Integrable (energy T μ (g i) β ε) T.critMeasure :=
        (hg i).2.2.1
      simp only [Finset.sum_insert hi]
      refine ⟨hi'.add ih.1, ?_⟩
      rw [integral_add hi' ih.1, ih.2, mean_energy T μ (g i) β ε]
  have hall : ∀ᵐ ω ∂T.critMeasure, ∀ i,
      Summable (fun l => ‖cutQ T μ (g i) β ε ω l‖ ^ 2) :=
    ae_all_iff.mpr fun i => (hg i).1.mono fun _ h => h.2
  have hfull : Integrable (energy T μ f β ε) T.critMeasure := hf.2.2.1
  calc
    largeEnergy T μ f β ε =
        ∫ ω, energy T μ f β ε ω ∂T.critMeasure :=
      mean_energy T μ f β ε
    _ ≤ ∫ ω, (n : ℝ) * (∑ i, energy T μ (g i) β ε ω) ∂T.critMeasure := by
      refine integral_mono_ae hfull ((hI Finset.univ).1.const_mul (n : ℝ)) ?_
      filter_upwards [hf.1, hall] with ω hω hω'
      exact energy_partition_le hsum hω.2 hω'
    _ = (n : ℝ) * ∑ i, largeEnergy T μ (g i) β ε := by
      rw [integral_const_mul, (hI Finset.univ).2]

end

/-- Proposition 6.1 follows from its restriction to tests supported
in disks of radius less than one hundredth of the diameter cutoff. -/
theorem combine_mean {T : PeriodicTriangulation} (bessel : InfiniteVolumeBesselStatement T)
    (loc : LocalMean T) : MeanSquare T := by
  intro ε he a b ht β hβ x R hR f hf
  let s : ℝ := β / 200
  have hs : 0 < s := by
    unfold s
    positivity
  have hsmall : 100 * s < β := by
    unfold s
    linarith only [hβ]
  obtain ⟨n, y, g, hg, hsum⟩ := partition_test hf hs
  have hlim (S : Finset (Fin n)) :
      Tendsto (fun k => ∑ i ∈ S, largeEnergy T (parameter a b) (g i) β (ε k))
        atTop (𝓝 0) := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert i S hi ih =>
      have h := loc ε he a b ht β hβ (y i) s hs hsmall (g i) (hg i)
      simpa only [Finset.sum_insert hi, add_zero] using h.add ih
  have hu := (hlim Finset.univ).const_mul (n : ℝ)
  rw [mul_zero] at hu
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [he.2.2.eventually (gt_mem_nhds zero_lt_one),
    hu.eventually (gt_mem_nhds hδ)] with k hk hbound
  have hf' := finite_moments bessel hR hf (he.1 k) hk.le (parameter a b) β
  have hg' (i : Fin n) :=
    finite_moments bessel hs (hg i) (he.1 k) hk.le (parameter a b) β
  have hnonneg : 0 ≤ largeEnergy T (parameter a b) f β (ε k) := by
    rw [mean_energy]
    exact integral_nonneg (energy_nonneg T (parameter a b) f β (ε k))
  rw [dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact lt_of_le_of_lt (largeEnergy_partition_le hsum hf' hg') hbound

end
end FixedChart
