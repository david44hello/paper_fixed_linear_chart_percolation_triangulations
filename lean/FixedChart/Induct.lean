-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import Mathlib
public import FixedChart.Defs
public import FixedChart.Finite
public import FixedChart.Locality
public import FixedChart.Initial
public import FixedChart.Mesh

@[expose] public section

/-! # Radius induction for the second and higher moments
Sections 4 and 5, version 1. -/

set_option autoImplicit false

open MeasureTheory BulkTransport PercolationRSW
open scoped Classical

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation}

private theorem sum_budget_pow_le {q n : ℕ} (hq : 1 ≤ q)
    (p : Patch T) (c : Fin n → Patch T)
    (hs : (∑ i, budget (c i)) ≤ budget p) :
    (∑ i, budget (c i) ^ q) ≤ budget p ^ q := by
  cases q with
  | zero => omega
  | succ k =>
    have hle (i : Fin n) : budget (c i) ≤ budget p := by
      refine le_trans ?_ hs
      exact Finset.single_le_sum (f := fun j => budget (c j))
        (fun j _ => budget_nonneg (c j)) (Finset.mem_univ i)
    calc
      (∑ i, budget (c i) ^ (k + 1)) ≤ ∑ i, budget p ^ k * budget (c i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (budget_nonneg (c i)) (hle i) k)
          (budget_nonneg (c i))
      _ = budget p ^ k * (∑ i, budget (c i)) := by rw [Finset.mul_sum]
      _ ≤ budget p ^ k * budget p :=
        mul_le_mul_of_nonneg_left hs (pow_nonneg (budget_nonneg p) k)
      _ = budget p ^ (k + 1) := (pow_succ _ _).symm

/-- A contracting moment recurrence on patches of at most half the
parent radius gives a uniform moment bound at every radius. -/
theorem radius_induction (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (q : ℕ) (hq : 1 ≤ q)
    (hstep : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧
      ∀ p : Patch T, r₀ < p.R →
        ∃ (n : ℕ) (c : Fin n → Patch T),
          (∀ i, (c i).R ≤ p.R / 2) ∧
          (∑ i, budget (c i)) ≤ budget p ∧
          (∫ ω, localMax p ω ^ (2*q) ∂T.critMeasure) ≤
            (1/2 : ℝ) * (∑ i, ∫ ω, localMax (c i) ω ^ (2*q) ∂T.critMeasure) +
              C * budget p ^ q) :
    Moment T q := by
  obtain ⟨r₀, C, hr₀, hC, hrec⟩ := hstep
  obtain ⟨A, hA, hinit⟩ := initial_bound hc rsw r₀ hr₀
  haveI : IsProbabilityMeasure T.critMeasure := prob T
  let K := max (A ^ (2*q)) (2*C)
  have hAK : A ^ (2*q) ≤ K := le_max_left _ _
  have hCK : 2*C ≤ K := le_max_right _ _
  have hK : 0 < K := (pow_pos hA (2*q)).trans_le hAK
  have hsmall (p : Patch T) (hp : p.R ≤ r₀) :
      (∫ ω, localMax p ω ^ (2*q) ∂T.critMeasure) ≤ K * budget p ^ q := by
    calc
      _ ≤ ∫ _ω, (A * Real.sqrt (budget p)) ^ (2*q) ∂T.critMeasure := by
        refine integral_mono (local_integrable hc p (fun z => z ^ (2*q)))
          (integrable_const _) ?_
        intro ω
        have hm : 0 ≤ localMax p ω := Real.sqrt_nonneg _
        exact pow_le_pow_left₀ hm (hinit p hp ω) (2*q)
      _ = A ^ (2*q) * budget p ^ q := by
        rw [integral_const, probReal_univ, one_smul, mul_pow,
          pow_mul (Real.sqrt (budget p)), Real.sq_sqrt (budget_nonneg p)]
      _ ≤ K * budget p ^ q :=
        mul_le_mul_of_nonneg_right hAK (pow_nonneg (budget_nonneg p) q)
  have hbound (n : ℕ) : ∀ p : Patch T, p.R ≤ (2 : ℝ) ^ n * r₀ →
      (∫ ω, localMax p ω ^ (2*q) ∂T.critMeasure) ≤ K * budget p ^ q := by
    induction n with
    | zero =>
      intro p hp
      exact hsmall p (by simpa only [pow_zero, one_mul] using hp)
    | succ n ih =>
      intro p hp
      rcases le_or_gt p.R r₀ with h | h
      · exact hsmall p h
      obtain ⟨m, c, hR, hb, hmoment⟩ := hrec p h
      have hhalf : p.R / 2 ≤ (2 : ℝ) ^ n * r₀ := by
        rw [pow_succ] at hp
        linarith only [hp]
      have hsum :
          (∑ i, ∫ ω, localMax (c i) ω ^ (2*q) ∂T.critMeasure) ≤
            K * budget p ^ q := by
        calc
          _ ≤ ∑ i, K * budget (c i) ^ q :=
            Finset.sum_le_sum fun i _ => ih (c i) ((hR i).trans hhalf)
          _ = K * (∑ i, budget (c i) ^ q) := by rw [Finset.mul_sum]
          _ ≤ K * budget p ^ q :=
            mul_le_mul_of_nonneg_left (sum_budget_pow_le hq p c hb) hK.le
      have herr := mul_le_mul_of_nonneg_right hCK (pow_nonneg (budget_nonneg p) q)
      refine hmoment.trans ?_
      linarith only [hsum, herr]
  refine ⟨K, hK, fun p => ?_⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p.R / r₀) (by norm_num : (1 : ℝ) < 2)
  exact hbound n p ((div_lt_iff₀ hr₀).mp hn).le

end
end FixedChart
