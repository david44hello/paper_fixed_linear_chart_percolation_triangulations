module
public import CriticalCharts.Defs

@[expose] public section

/-! # Algebra of the two distributional equations
Version 1. Separate the nonzero test and energy inequalities from their consequences. -/

open Filter Topology PercolationRSW BulkTransport
open scoped ComplexConjugate
noncomputable section
namespace CriticalCharts

/-- Algebraic conclusion of Proposition 2.8(ii), with a nonzero pair of
distributional tests and the quantitative nondegeneracy inequality. -/
theorem rigidity {a b u v : ℂ} {P Q : ℝ}
    (hQ : 0 ≤ Q) (hPQ : Q < P)
    (hnd : (Real.sqrt P - Real.sqrt Q) / (Real.sqrt P + Real.sqrt Q) ≤
      1 - 2 * a.re - 2 * ‖b‖)
    (ht : u ≠ 0 ∨ v ≠ 0)
    (h₁ : (1 - a) * u - b * v = 0)
    (h₂ : conj b * u + conj a * v = 0) :
    let μ := -b / (1 - a)
    a.im = 0 ∧ a.re ≤ 0 ∧ a.re ^ 2 - a.re = ‖b‖ ^ 2 ∧
    ‖μ‖ < 1 ∧ (1 - ‖μ‖) / (1 + ‖μ‖) = 1 - 2 * a.re - 2 * ‖b‖ ∧
    ‖μ‖ ≤ Real.sqrt (Q / P) ∧ Real.sqrt (Q / P) < 1 := by
  have hd : (1 - a) * conj a + b * conj b = 0 := by
    rcases ht with hu | hv
    · apply (mul_eq_zero.mp (show ((1-a)*conj a + b*conj b) * u = 0 from
        by linear_combination conj a * h₁ + b * h₂)).resolve_right hu
    · apply (mul_eq_zero.mp (show ((1-a)*conj a + b*conj b) * v = 0 from
        by linear_combination -conj b * h₁ + (1-a) * h₂)).resolve_right hv
  rw [sub_mul, one_mul, Complex.mul_conj, Complex.mul_conj, ← Complex.sq_norm,
    ← Complex.sq_norm] at hd
  have hi := congrArg Complex.im hd
  have hr := congrArg Complex.re hd
  simp only [Complex.add_im, Complex.sub_im, Complex.conj_im, Complex.ofReal_im,
    Complex.zero_im, sub_zero, add_zero, neg_eq_zero] at hi
  simp only [Complex.add_re, Complex.sub_re, Complex.conj_re, Complex.ofReal_re,
    Complex.zero_re] at hr
  have hreal : (a.re : ℂ) = a := by apply Complex.ext <;> simp [hi]
  have he : a.re ^ 2 - a.re = ‖b‖ ^ 2 := by
    have hnorm : ‖a‖ ^ 2 = a.re ^ 2 := by
      rw [← hreal, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.ofReal_re]
    linarith
  have hp := hQ.trans_lt hPQ
  have hs : 0 < Real.sqrt P := Real.sqrt_pos.mpr hp
  have hlt := Real.sqrt_lt_sqrt hQ hPQ
  have hsum : 0 < Real.sqrt P + Real.sqrt Q := by positivity
  have hp' := lt_of_lt_of_le (div_pos (sub_pos.mpr hlt) hsum) hnd
  have ha : a.re ≤ 0 := by
    by_contra! hpos
    have h1 : a.re < 1 := by linarith [norm_nonneg b]
    nlinarith [sq_nonneg ‖b‖]
  have hden : 0 < 1 - a.re := by linarith
  have hnorm : ‖1 - a‖ = 1 - a.re := by
    rw [← hreal, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hden, Complex.ofReal_re]
  let μ := -b / (1-a)
  have hm : ‖μ‖ = ‖b‖ / (1-a.re) := by rw [show μ = _ from rfl, norm_div, norm_neg, hnorm]
  have hsmall : ‖μ‖ < 1 := by
    rw [hm, div_lt_one hden]
    linarith
  have hcross : (1 - ‖μ‖) / (1 + ‖μ‖) = 1 - 2 * a.re - 2 * ‖b‖ := by
    apply (div_eq_iff (by positivity : (1 : ℝ) + ‖μ‖ ≠ 0)).mpr
    rw [hm]
    field_simp
    nlinarith
  rw [← hcross] at hnd
  have hbound := (div_le_div_iff₀ hsum (by positivity : 0 < 1 + ‖μ‖)).mp hnd
  refine ⟨hi, ha, he, hsmall, hcross, ?_, ?_⟩
  · rw [Real.sqrt_div hQ, le_div_iff₀ hs]
    nlinarith
  · rw [Real.sqrt_div hQ, div_lt_one hs]
    exact hlt

/-- A nonzero test and the quantitative wave estimate are open analytic
steps. Giving them names keeps the reduction separate from those proofs. -/
def Nondegenerate (T : PeriodicTriangulation) : Prop :=
  ∀ ε, Microscopic ε → ∀ a b, Transports T ε a b →
    (Real.sqrt T.Ap - Real.sqrt T.Aq) / (Real.sqrt T.Ap + Real.sqrt T.Aq) ≤
      1 - 2 * a.re - 2 * ‖b‖

def NonzeroPair (T : PeriodicTriangulation) : Prop :=
  ∀ ε, Microscopic ε → ∀ a b, Transports T ε a b →
    ∃ u v : ℂ, (u ≠ 0 ∨ v ≠ 0) ∧ (1 - a) * u - b * v = 0 ∧
      conj b * u + conj a * v = 0

theorem energy_order (T : PeriodicTriangulation) : 0 ≤ T.Aq ∧ T.Aq < T.Ap := by
  constructor
  · have := T.fundArea_pos
    unfold PeriodicTriangulation.Aq
    positivity
  · linarith [T.Ap_sub_Aq, show 0 < Real.sqrt 3 by positivity]

theorem rigidity_of_tests {T : PeriodicTriangulation}
    (h : Nondegenerate T) (hp : NonzeroPair T) : RigidityStatement T := by
  intro ε he a b hab
  obtain ⟨u,v,hne,h₁,h₂⟩ := hp ε he a b hab
  exact rigidity (energy_order T).1 (energy_order T).2 (h ε he a b hab) hne h₁ h₂

theorem field_transform {a b : ℂ} (hi : a.im = 0) (ha : a.re ≤ 0)
    (he : a.re ^ 2 - a.re = ‖b‖ ^ 2) (U Q : ℂ) :
    let μ := parameter a b
    let V := U + Q
    let R := Q - a * V - b * conj V
    Q + μ * conj U = R - μ * conj R := by
  have hreal : (a.re : ℂ) = a := by apply Complex.ext <;> simp [hi]
  have hc : conj a = a := by rw [← hreal, Complex.conj_ofReal]
  have hne : 1 - a ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have he' := congrArg Complex.ofReal he
  rw [Complex.ofReal_sub, Complex.ofReal_pow, hreal, Complex.sq_norm, ← Complex.mul_conj] at he'
  dsimp only [parameter]
  rw [map_sub, map_sub, map_mul, map_mul, hc, Complex.conj_conj, map_add]
  field_simp
  linear_combination -(U + Q) * he'

end CriticalCharts
end
