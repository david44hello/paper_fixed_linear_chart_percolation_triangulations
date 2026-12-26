module
public import CriticalCharts.Moments
public import CriticalCharts.Waves

@[expose] public section

/-! # The two residual pairings and the transformed one
Version 1. All products use one cutoff. Complex conjugation acts on
the residual, the velocity, or both, as the expansion dictates. -/

open MeasureTheory PercolationRSW BulkTransport Filter
open scoped Topology ComplexConjugate Classical

namespace CriticalCharts
noncomputable section

def combine (μ A B : ℂ) : ℂ := (A - μ * conj B) + μ * (B - μ * conj A)

theorem combine_mul (μ V R : ℂ) :
    chart μ V * (R - μ * conj R) = combine μ (V * R) (conj V * R) := by
  rw [combine, chart, map_mul, map_mul, Complex.conj_conj]
  ring

private theorem combine_tsum {ι : Type} (μ : ℂ) {A B : ι → ℂ}
    (hA : Summable A) (hB : Summable B) :
    (∑' i, combine μ (A i) (B i)) = combine μ (∑' i, A i) (∑' i, B i) := by
  have ha := hA.star
  have hb := hB.star
  change Summable (fun i => conj (A i)) at ha
  change Summable (fun i => conj (B i)) at hb
  unfold combine
  rw [(hA.sub (hb.mul_left μ)).tsum_add ((hB.sub (ha.mul_left μ)).mul_left μ),
    hA.tsum_sub (hb.mul_left μ), tsum_mul_left, tsum_mul_left,
    hB.tsum_sub (ha.mul_left μ), tsum_mul_left, Complex.conj_tsum, Complex.conj_tsum]

private theorem combine_integral {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (μ : ℂ) {A B : Ω → ℂ} (ha : Integrable A P) (hb : Integrable B P) :
    (∫ ω, combine μ (A ω) (B ω) ∂P) = combine μ (∫ ω, A ω ∂P) (∫ ω, B ω ∂P) := by
  have ha' : Integrable (fun ω => conj (A ω)) P := Complex.conjCLE.toContinuousLinearMap.integrable_comp ha
  have hb' : Integrable (fun ω => conj (B ω)) P := Complex.conjCLE.toContinuousLinearMap.integrable_comp hb
  unfold combine
  rw [integral_add (ha.sub' (hb'.const_mul μ)) ((hb.sub' (ha'.const_mul μ)).const_mul μ),
    integral_sub ha (hb'.const_mul μ), integral_const_mul, integral_const_mul,
    integral_sub hb (ha'.const_mul μ), integral_const_mul, integral_conj, integral_conj]

variable (T : PeriodicTriangulation)

def residual (a b : ℂ) (f : ℂ → ℝ) (r ε : ℝ) (ω : T.V → Bool) (l : T.Label) :=
  if T.IsActiveLabel ω l ∧ large T ε r l then
    let V := fieldV T ε 0 f ω l
    fieldQ T ε 0 f ω l - a * V - b * conj V
  else 0

def raw (a b : ℂ) (f : ℂ → ℝ) (r ε : ℝ) (s : Bool) (ω : T.V → Bool) (l : T.Label) :=
  let V := fieldV T ε 0 f ω l
  (if s then conj V else V) * residual T a b f r ε ω l

def rawMean (a b : ℂ) (f : ℂ → ℝ) (r ε : ℝ) (s : Bool) :=
  ∫ ω, (∑' l, raw T a b f r ε s ω l) ∂T.critMeasure

def RawFinite (a b : ℂ) (f : ℂ → ℝ) (r ε : ℝ) :=
  ∀ s, (∀ᵐ ω ∂T.critMeasure, Summable (raw T a b f r ε s ω)) ∧
    Integrable (fun ω => ∑' l, raw T a b f r ε s ω l) T.critMeasure

variable {T} {a b : ℂ} {f : ℂ → ℝ} {r ε : ℝ}

theorem cut_transform (hi : a.im = 0) (ha : a.re ≤ 0) (he : a.re^2-a.re = ‖b‖^2)
    (ω : T.V → Bool) (l : T.Label) :
    cutPair T (parameter a b) f r ε ω l =
    combine (parameter a b) (raw T a b f r ε false ω l) (raw T a b f r ε true ω l) := by
  have hv : fieldV T ε 0 f ω l = fieldU T ε f ω l + fieldQ T ε 0 f ω l := by
    simp [fieldV, fieldU, fieldQ, chart, PeriodicTriangulation.VfieldInf, mul_add]
  have hv' : fieldV T ε (parameter a b) f ω l = chart (parameter a b) (fieldV T ε 0 f ω l) := by
    simp [fieldV, chart]; ring
  have hq : fieldQ T ε (parameter a b) f ω l =
      fieldQ T ε 0 f ω l + parameter a b * conj (fieldU T ε f ω l) := by
    simp [fieldQ, fieldU]; ring
  simp only [cutPair, raw, Bool.false_eq_true, ↓reduceIte, ← combine_mul, hv', cutQ, residual]
  split
  · rw [hq, hv]
    exact congrArg _ (field_transform hi ha he (fieldU T ε f ω l) (fieldQ T ε 0 f ω l))
  · simp

theorem mean_transform (hi : a.im = 0) (ha : a.re ≤ 0) (he : a.re^2-a.re = ‖b‖^2)
    (hs : RawFinite T a b f r ε) :
    pairMean T (parameter a b) f r ε =
    combine (parameter a b) (rawMean T a b f r ε false) (rawMean T a b f r ε true) := by
  unfold pairMean rawMean
  rw [← combine_integral _ (hs false).2 (hs true).2]
  apply integral_congr_ae
  filter_upwards [(hs false).1,(hs true).1] with ω h₁ h₂
  rw [← combine_tsum _ h₁ h₂]
  exact tsum_congr fun _ => cut_transform hi ha he _ _

/-- The open cutoff estimates on the two original residuals. -/
def CutoffEstimates (T : PeriodicTriangulation) : Prop :=
  ∀ ε, Microscopic ε → ∀ a b, Transports T ε a b →
    ∀ f, IsTest 0 3 f →
      (∀ᶠ i in cutMesh, FiniteMoments T (parameter a b) f i.1 (ε i.2) ∧
        RawFinite T a b f i.1 (ε i.2)) ∧
      ∀ s, Tendsto (fun i : ℝ × ℕ => rawMean T a b f i.1 (ε i.2) s) cutMesh (𝓝 0)

theorem pairing_of_cutoff (rig : RigidityStatement T) (hc : CutoffEstimates T) :
    PairingEstimate T := by
  intro ε hε a b ht μ f hf
  obtain ⟨hs,hl⟩ := hc ε hε a b ht f hf
  obtain ⟨hi,ha,he,_⟩ := rig ε hε a b ht
  refine ⟨hs.mono fun _ h => h.1,?_⟩
  have hcont : Continuous (fun p : ℂ × ℂ => combine (parameter a b) p.1 p.2) := by
    unfold combine
    fun_prop
  have hlim := (hcont.tendsto _).comp ((hl false).prodMk_nhds (hl true))
  simp only [show combine (parameter a b) 0 0 = 0 by simp [combine]] at hlim
  exact hlim.congr' (hs.mono fun _ h => (mean_transform hi ha he h.2).symm)

end
end CriticalCharts
