module
public import CriticalCharts.Rigidity
public import Mathlib.Order.Filter.Curry

@[expose] public section

/-! # From polarized tests to the quantitative energy inequality
Version 1. The order of limits is mesh first, then high frequency.
No limit of the unpolarized V-energy is assumed. -/

open PercolationRSW BulkTransport MeasureTheory Filter
open scoped Topology ComplexConjugate

namespace CriticalCharts
noncomputable section

theorem energy_identity (U Q a b : ℂ) :
    let V := U + Q
    let R := Q - a * V - b * conj V
    ‖U‖ ^ 2 - ‖Q‖ ^ 2 =
      (1 - 2 * a.re) * ‖V‖ ^ 2 - 2 * (b * conj V ^ 2).re - 2 * (R * conj V).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

theorem worst_phase (b : ℂ) : ∃ q : ℂ, ‖q‖ = 1 ∧ b * q = (‖b‖ : ℂ) := by
  by_cases h : b = 0
  · exact ⟨1, norm_one, by simp [h]⟩
  have hb := norm_pos_iff.mpr h
  refine ⟨conj b / (‖b‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hb, div_self hb.ne']
  · rw [← mul_div_assoc, Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_pow,
      sq, mul_div_cancel_right₀ _ (by exact_mod_cast hb.ne')]

/-- Uniform upper bound by the sum of the two limiting root energies.
The joint law of the two fields is not required. -/
theorem wave_bound {ι : Type} {l : Filter ι} [l.NeBot] {P Q c : ℝ}
    (hQ : 0 ≤ Q) (hPQ : Q < P) {A B V : ι → ℝ}
    (ha : Tendsto A l (𝓝 P)) (hb : Tendsto B l (𝓝 Q))
    (hv : ∀ᶠ i in l, 0 ≤ V i ∧ V i ≤ (Real.sqrt (A i) + Real.sqrt (B i))^2)
    (hl : Tendsto (fun i => c * V i) l (𝓝 (P-Q))) :
    (Real.sqrt P - Real.sqrt Q) / (Real.sqrt P + Real.sqrt Q) ≤ c := by
  have hp := hQ.trans_lt hPQ
  have hc : 0 < c := by
    obtain ⟨i, hpos, hi⟩ := ((hl.eventually (lt_mem_nhds (sub_pos.mpr hPQ))).and hv).exists
    exact pos_of_mul_pos_left hpos hi.1
  have h := le_of_tendsto_of_tendsto hl
    (((ha.sqrt.add hb.sqrt).pow 2).const_mul c)
    (hv.mono fun _ hi => mul_le_mul_of_nonneg_left hi.2 hc.le)
  have hs : 0 < Real.sqrt P + Real.sqrt Q := by positivity
  apply (div_le_iff₀ hs).mpr
  apply le_of_mul_le_mul_right _ hs
  linarith only [h, Real.sq_sqrt hp.le, Real.sq_sqrt hQ]

def totalEnergy (T : PeriodicTriangulation)
    (W : (T.V → Bool) → T.Label → ℂ) : ℝ :=
  ∫ ω, (∑' l, ‖W ω l‖ ^ 2) ∂T.critMeasure

def polarization (T : PeriodicTriangulation)
    (W : (T.V → Bool) → T.Label → ℂ) : ℂ :=
  ∫ ω, (∑' l, conj (W ω l) ^ 2) ∂T.critMeasure

def fieldU (T : PeriodicTriangulation) (ε : ℝ) (f : ℂ → ℝ)
    (ω : T.V → Bool) (l : T.Label) : ℂ :=
  (ε : ℂ) * T.UfieldInf (fun t => (f ((ε : ℂ) * T.barycenter t) : ℂ)) ω l

abbrev waveFilter := (atTop : Filter ℕ).curry (atTop : Filter ℕ)

instance : waveFilter.NeBot := by
  refine ⟨fun hbot => ?_⟩
  have hf : ∀ᶠ _ in waveFilter, False := by rw [hbot]; simp
  obtain ⟨_,hb⟩ := (eventually_curry_iff.mp hf).exists
  exact hb.exists.choose_spec

/-- Outstanding estimates for the modulated wave family. The first two
limits express normalized Bessel energies. The last two are the
anisotropic identity and polarization error respectively. -/
def Waves (T : PeriodicTriangulation) : Prop :=
  ∀ ε, Microscopic ε → ∀ a b, Transports T ε a b → ∀ q : ℂ, ‖q‖ = 1 →
    ∃ f : ℕ → ℂ → ℝ,
      let A := fun i : ℕ × ℕ => totalEnergy T (fieldU T (ε i.2) (f i.1))
      let B := fun i : ℕ × ℕ => totalEnergy T (fieldQ T (ε i.2) 0 (f i.1))
      let W := fun i : ℕ × ℕ => fieldV T (ε i.2) 0 (f i.1)
      let V := fun i => totalEnergy T (W i)
      let Z := fun i => polarization T (W i)
      Tendsto A waveFilter (𝓝 T.Ap) ∧ Tendsto B waveFilter (𝓝 T.Aq) ∧
      (∀ᶠ i in waveFilter, 0 ≤ V i ∧ V i ≤ (Real.sqrt (A i) + Real.sqrt (B i))^2) ∧
      Tendsto (fun i => (1 - 2*a.re) * V i - 2 * (b * Z i).re) waveFilter (𝓝 (T.Ap - T.Aq)) ∧
      Tendsto (fun i => Z i - q * (V i : ℂ)) waveFilter (𝓝 0)

theorem nondegenerate_of_waves {T : PeriodicTriangulation} (h : Waves T) :
    Nondegenerate T := by
  intro ε he a b ht
  obtain ⟨q,hq,hb⟩ := worst_phase b
  obtain ⟨f,hA,hB,hV,hE,hZ⟩ := h ε he a b ht q hq
  have herr := ((Complex.continuous_re.tendsto _).comp (hZ.const_mul b)).const_mul (2 : ℝ)
  simp only [mul_zero, Complex.zero_re] at herr
  refine wave_bound (energy_order T).1 (energy_order T).2 hA hB hV ?_
  have hlim := hE.add herr
  rw [add_zero] at hlim
  apply hlim.congr'
  filter_upwards with i
  simp only [Function.comp_apply, mul_sub b, ← mul_assoc b q, hb, Complex.sub_re,
    Complex.re_ofReal_mul, Complex.ofReal_re]
  ring

end
end CriticalCharts
