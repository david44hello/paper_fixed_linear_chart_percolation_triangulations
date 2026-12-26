-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Mesh

@[expose] public section

/-! # From dyadic moments to all positive orders
Conclusion of Theorem 2.1, version 1. -/

set_option autoImplicit false

open Filter MeasureTheory BulkTransport PercolationRSW
open scoped Classical

namespace FixedChart
noncomputable section

/-- Monotonicity of probability norms for the local maximum. Jensen's
inequality is applied with exponent `r / q`, which is at least one even
when the smaller order `q` is below one. -/
private theorem localMax_norm_mono {T : PeriodicTriangulation}
    (hc : VertexCovered T) (p : Patch T) {q r : ℝ}
    (hq : 0 < q) (hqr : q ≤ r) :
    (∫ ω, localMax p ω ^ q ∂T.critMeasure) ^ (1 / q) ≤
      (∫ ω, localMax p ω ^ r ∂T.critMeasure) ^ (1 / r) := by
  letI : IsProbabilityMeasure T.critMeasure := prob T
  have hr : 0 < r := hq.trans_le hqr
  have hratio : 1 ≤ r / q := (one_le_div hq).mpr hqr
  have hx (ω : T.V → Bool) : 0 ≤ localMax p ω := Real.sqrt_nonneg _
  have hxq (ω : T.V → Bool) : 0 ≤ localMax p ω ^ q :=
    Real.rpow_nonneg (hx ω) q
  have hmem : ∀ᵐ ω ∂T.critMeasure, localMax p ω ^ q ∈ Set.Ici (0 : ℝ) :=
    Eventually.of_forall hxq
  have hcont : Continuous (fun x : ℝ => x ^ (r / q)) :=
    continuous_id.rpow_const (fun _ => Or.inr (div_pos hr hq).le)
  have hj : (∫ ω, localMax p ω ^ q ∂T.critMeasure) ^ (r / q) ≤
      ∫ ω, (localMax p ω ^ q) ^ (r / q) ∂T.critMeasure :=
    (convexOn_rpow hratio).map_integral_le hcont.continuousOn isClosed_Ici
      hmem (local_integrable hc p (fun x => x ^ q))
      (local_integrable hc p (fun x => (x ^ q) ^ (r / q)))
  have hpow (ω : T.V → Bool) :
      (localMax p ω ^ q) ^ (r / q) = localMax p ω ^ r := by
    rw [← Real.rpow_mul (hx ω), mul_comm q, div_mul_cancel₀ _ hq.ne']
  simp only [hpow] at hj
  have hi : 0 ≤ ∫ ω, localMax p ω ^ q ∂T.critMeasure :=
    integral_nonneg hxq
  have hroot : r / q * (1 / r) = 1 / q := by
    rw [div_mul_eq_mul_div, mul_comm r, one_div_mul_cancel hr.ne']
  have hle := Real.rpow_le_rpow (Real.rpow_nonneg hi (r / q)) hj
    (by positivity : 0 ≤ 1 / r)
  rwa [← Real.rpow_mul hi, hroot] at hle

/-- The dyadic even moment estimates imply the maximal rim inequality
at every positive real order, uniformly over patches. The power identities
also hold for zero budget. -/
theorem maximal_of_dyadic {T : PeriodicTriangulation} (hc : VertexCovered T)
    (rsw : AllScalesRSWStatement T) (h : ∀ n : ℕ, Moment T (2^n)) : Maximal T := by
  intro q hq
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt q (by norm_num : (1 : ℝ) < 2)
  let k : ℕ := 2 * 2 ^ n
  have hqk : q ≤ (k : ℝ) := by
    dsimp only [k]
    push_cast
    linarith only [hq, hn]
  have hk : 0 < (k : ℝ) := hq.trans_le hqk
  obtain ⟨C, hC, hmoment⟩ := h n
  refine ⟨C ^ (1 / (k : ℝ)), Real.rpow_pos_of_pos hC _, ?_⟩
  intro p
  refine ⟨attained hc rsw p, local_integrable hc p (fun x => x ^ q), ?_⟩
  have hi : 0 ≤ ∫ ω, localMax p ω ^ k ∂T.critMeasure := by
    apply integral_nonneg
    intro ω
    have hx : 0 ≤ localMax p ω := Real.sqrt_nonneg _
    exact pow_nonneg hx k
  have hs : Real.sqrt (budget p) ^ k = budget p ^ (2 ^ n : ℕ) := by
    dsimp only [k]
    rw [pow_mul, Real.sq_sqrt (budget_nonneg p)]
  have hroot : (budget p ^ (2 ^ n : ℕ)) ^ (1 / (k : ℝ)) =
      Real.sqrt (budget p) := by
    rw [← hs, ← Real.rpow_natCast,
      ← Real.rpow_mul (Real.sqrt_nonneg (budget p)),
      mul_comm (k : ℝ), one_div_mul_cancel hk.ne', Real.rpow_one]
  calc
    (∫ ω, localMax p ω ^ q ∂T.critMeasure) ^ (1 / q)
        ≤ (∫ ω, localMax p ω ^ k ∂T.critMeasure) ^ (1 / (k : ℝ)) := by
          simpa only [Real.rpow_natCast] using localMax_norm_mono hc p hq hqk
    _ ≤ (C * budget p ^ (2 ^ n : ℕ)) ^ (1 / (k : ℝ)) :=
      Real.rpow_le_rpow hi (hmoment p) (by positivity)
    _ = C ^ (1 / (k : ℝ)) * Real.sqrt (budget p) := by
      rw [Real.mul_rpow hC.le (pow_nonneg (budget_nonneg p) _), hroot]

end
end FixedChart
