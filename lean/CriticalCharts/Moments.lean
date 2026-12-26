module
public import CriticalCharts.Disk
public import BulkTransport.Example
public import Mathlib.Order.Filter.Curry
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-! # Large-label moments
Version 1. The pairing estimate is only along the transport sequence.
The subtracted second moments are taken at all positive meshes. -/

open Filter MeasureTheory BulkTransport PercolationRSW
open scoped Topology Classical ComplexConjugate

namespace CriticalCharts
noncomputable section

abbrev cutMesh := (𝓝[>] (0 : ℝ)).curry (atTop : Filter ℕ)

theorem Iterated.along {E : Type} [MetricSpace E] {F : ℝ → ℝ → E} {y : E}
    (h : Iterated F y) {ε : ℕ → ℝ} (he : Microscopic ε) :
    Tendsto (fun i : ℝ × ℕ => F i.1 (ε i.2)) cutMesh (𝓝 y) := by
  have hε : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨he.2.2, Eventually.of_forall he.1⟩
  refine Metric.tendsto_nhds.mpr fun δ hδ => eventually_curry_iff.mpr ?_
  filter_upwards [h δ hδ] with b hb
  exact hε.eventually hb

theorem positive_test : ∃ f, IsTest 0 3 f ∧ 0 < mass f := by
  obtain ⟨_, _, f, _, _, hf, h0, _⟩ := planeExample
  refine ⟨f, hf, ?_⟩
  unfold mass
  apply (hf.1.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
  · simpa only [pow_two] using (hf.2.1.mul_right (f' := f))
  · exact fun z => sq_nonneg _
  · simp [h0]

variable (T : PeriodicTriangulation)

def cutQ (μ : ℂ) (f : ℂ → ℝ) (b ε : ℝ) (ω : T.V → Bool) (l : T.Label) :=
  if T.IsActiveLabel ω l ∧ large T ε b l then fieldQ T ε μ f ω l else 0

def cutPair (μ : ℂ) (f : ℂ → ℝ) (b ε : ℝ) (ω : T.V → Bool) (l : T.Label) :=
  fieldV T ε μ f ω l * cutQ T μ f b ε ω l

def pairMean (μ : ℂ) (f : ℂ → ℝ) (b ε : ℝ) :=
  ∫ ω, (∑' l, cutPair T μ f b ε ω l) ∂T.critMeasure

/-- Only the absolute summability and integrability needed to subtract
squares from the complex pairing. -/
def FiniteMoments (μ : ℂ) (f : ℂ → ℝ) (b ε : ℝ) : Prop :=
  (∀ᵐ ω ∂T.critMeasure, Summable (cutPair T μ f b ε ω) ∧
    Summable (fun l => ‖cutQ T μ f b ε ω l‖ ^ 2)) ∧
  Integrable (fun ω => ∑' l, cutPair T μ f b ε ω l) T.critMeasure ∧
  Integrable (fun ω => ∑' l, ‖cutQ T μ f b ε ω l‖ ^ 2) T.critMeasure ∧
  Integrable (fun ω => ∑' l, (cutQ T μ f b ε ω l) ^ 2) T.critMeasure

variable {T}

theorem cut_bound {μ : ℂ} {f : ℂ → ℝ} {b ε : ℝ} (h : FiniteMoments T μ f b ε) :
    ‖pairMean T μ f b ε - largeProduct T μ f b ε‖ ≤ largeEnergy T μ f b ε := by
  let Q := cutQ T μ f b ε
  let P := cutPair T μ f b ε
  have hs (ω : T.V → Bool) (hω : Summable (fun l => ‖Q ω l‖^2)) :
      Summable (fun l => ‖Q ω l ^ 2‖) := by simpa only [norm_pow] using hω
  have diff : largeProduct T μ f b ε = pairMean T μ f b ε -
      ∫ ω, (∑' l, Q ω l ^ 2) ∂T.critMeasure := by
    unfold largeProduct pairMean
    rw [← integral_sub h.2.1 h.2.2.2]
    apply integral_congr_ae
    filter_upwards [h.1] with ω hω
    rw [← hω.1.tsum_sub (hs ω hω.2).of_norm]
    apply tsum_congr
    intro l
    simp only [cutPair, Q, cutQ]
    split <;> ring
  rw [diff, sub_sub_cancel]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hE : largeEnergy T μ f b ε =
      ∫ ω, (∑' l, ‖Q ω l‖ ^ 2) ∂T.critMeasure := by
    unfold largeEnergy
    apply integral_congr_ae
    filter_upwards with ω
    apply tsum_congr
    intro l
    simp only [Q, cutQ]
    split <;> simp
  rw [hE]
  apply integral_mono_ae h.2.2.2.norm h.2.2.1
  filter_upwards [h.1] with ω hω
  simpa only [norm_pow] using norm_tsum_le_tsum_norm (hs ω hω.2)

/-- An open analytic input in the disk proof. -/
def PairingEstimate (T : PeriodicTriangulation) : Prop :=
  ∀ ε, Microscopic ε → ∀ a b, Transports T ε a b →
    let μ := parameter a b
    ∀ f, IsTest 0 3 f →
      (∀ᶠ i in cutMesh, FiniteMoments T μ f i.1 (ε i.2)) ∧
      Tendsto (fun i : ℝ × ℕ => pairMean T μ f i.1 (ε i.2)) cutMesh (𝓝 0)

theorem moment_bound (sub : SubtractionStatement T) (pair : PairingEstimate T)
    {ε : ℕ → ℝ} (he : Microscopic ε) {a b : ℂ} (h : Transports T ε a b) :
    ‖crossDensity T (parameter a b)‖ ≤ excess T (parameter a b) := by
  obtain ⟨f, hf, hpos⟩ := positive_test
  obtain ⟨he₁, he₂⟩ := sub.2 (parameter a b) 0 3 (by norm_num) f hf
  obtain ⟨hfinit, hp⟩ := pair ε he a b h f hf
  have : cutMesh.NeBot := by
    refine ⟨fun hbot => ?_⟩
    have hf' : ∀ᶠ _ in cutMesh, False := by rw [hbot]; simp
    obtain ⟨_, hb⟩ := (eventually_curry_iff.mp hf').exists
    exact hb.exists.choose_spec
  have hm := le_of_tendsto_of_tendsto ((hp.sub (he₂.along he)).norm) (he₁.along he)
    (hfinit.mono fun _ hi => cut_bound hi)
  rw [zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at hm
  exact le_of_mul_le_mul_right hm hpos

/-- The full disk statement follows from the two moment inputs and rigidity. -/
theorem disk_of_moments (sub : SubtractionStatement T) (pair : PairingEstimate T)
    (rig : RigidityStatement T) : DiskStatement T := by
  obtain ⟨w, hw⟩ := canonical_exists sub.1
  have hn : 0 ≤ normalized T w := div_nonneg (sub.1 w) (inside_sq hw.1).le
  refine ⟨w, hw, hn, ?_, ?_⟩
  · exact (div_lt_one (by positivity : 0 < normalized T w + Real.sqrt 3)).mpr
      (lt_add_of_pos_right _ (by positivity))
  · intro ε he a b h
    exact localize hw (rig ε he a b h).2.2.2.1 hn (moment_bound sub pair he h)

end
end CriticalCharts
