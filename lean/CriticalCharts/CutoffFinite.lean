module
public import CriticalCharts.Integrable

@[expose] public section

/-! # Integrability at a fixed positive mesh
Version 1. The mesh bound is uniform in the cutoff, test center,
and coefficients. No moment estimates beyond the Bessel identities. -/

open Filter MeasureTheory BulkTransport PercolationRSW
open scoped Classical Topology ComplexConjugate

namespace CriticalCharts
noncomputable section

variable {T : PeriodicTriangulation} {E : Type} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]

def sample (T : PeriodicTriangulation) (ε : ℝ) (f : ℂ → ℝ) (t : T.F) : ℂ :=
  (f ((ε : ℂ) * T.barycenter t) : ℂ)

def uval (T : PeriodicTriangulation) (ε : ℝ) (f : ℂ → ℝ) :=
  T.UfieldInf (sample T ε f)

def qval (T : PeriodicTriangulation) (ε : ℝ) (f : ℂ → ℝ) :=
  T.QfieldInf (sample T ε f)

def Qform (ε : ℝ) (μ u q : ℂ) : ℂ := ε * (q + μ * conj u)
def Vform (ε : ℝ) (μ u q : ℂ) : ℂ := ε * chart μ (u+q)
def Rform (ε : ℝ) (a b u q : ℂ) : ℂ :=
  Qform ε 0 u q - a * Vform ε 0 u q - b * conj (Vform ε 0 u q)
def Sform (ε : ℝ) (s : Bool) (u q : ℂ) : ℂ :=
  if s then conj (Vform ε 0 u q) else Vform ε 0 u q

theorem controlQ (ε : ℝ) (μ : ℂ) : Controlled (Qform ε μ) :=
  (q_control.add (u_control.star.mul μ)).mul ε

theorem controlV (ε : ℝ) (μ : ℂ) : Controlled (Vform ε μ) :=
  ((u_control.add q_control).add ((u_control.add q_control).star.mul μ)).mul ε

theorem controlR (ε : ℝ) (a b : ℂ) : Controlled (Rform ε a b) :=
  ((controlQ ε 0).sub ((controlV ε 0).mul a)).sub ((controlV ε 0).star.mul b)

theorem controlS (ε : ℝ) (s : Bool) : Controlled (Sform ε s) := by
  cases s
  · exact controlV ε 0
  · exact (controlV ε 0).star

variable {x : ℂ} {R ε : ℝ} {f : ℂ → ℝ}

theorem masked (hb : InfiniteVolumeBesselStatement T) (hr : 0 < R)
    (hf : IsTest x R f) (hε : 0 < ε) (hε' : ε ≤ 1)
    (P : T.Label → Prop) (G : ℂ → ℂ → E)
    (F : (T.V → Bool) → T.Label → E)
    (heq : ∀ ω l, F ω l = if T.IsActiveLabel ω l ∧ P l then
      G (uval T ε f ω l) (qval T ε f ω l) else 0)
    {C : ℝ} (hc : 0 ≤ C)
    (hG : ∀ u q, ‖G u q‖ ≤ C * (‖u‖^2 + ‖q‖^2)) :
    (∀ ω, Summable (F ω)) ∧ Integrable (fun ω => ∑' l, F ω l) T.critMeasure := by
  let H := fun l u q => if P l then G u q else 0
  have hH : ∀ l u q, ‖H l u q‖ ≤ C * (‖u‖^2 + ‖q‖^2) := by
    intro l u q
    unfold H
    split
    · exact hG u q
    · rw [norm_zero]; positivity
  have hz : G 0 0 = 0 := norm_le_zero_iff.mp (by simpa using hG 0 0)
  have hF : F = fun ω l => H l (uval T ε f ω l) (qval T ε f ω l) := by
    funext ω l
    rw [heq]
    by_cases ha : T.IsActiveLabel ω l
    · simp [ha,H]
    · obtain ⟨hu,hq⟩ := inactive_fields T ω l ha (sample T ε f)
      simp [ha,H,uval,qval,hu,hq,hz]
  obtain ⟨s,hs⟩ := test_support T hr hf hε hε'
  rw [hF]
  exact quadratic_statistic hb (g := sample T ε f) (s := s) hs H hH

theorem finite_moments (hb : InfiniteVolumeBesselStatement T) (hr : 0 < R)
    (hf : IsTest x R f) (hε : 0 < ε) (hε' : ε ≤ 1) (μ : ℂ) (r : ℝ) :
    FiniteMoments T μ f r ε := by
  obtain ⟨A,hA,hq⟩ := (controlQ ε μ).product (controlQ ε μ)
  obtain ⟨B,hB,hv⟩ := (controlV ε μ).product (controlQ ε μ)
  have hp := masked hb hr hf hε hε' (large T ε r)
    (fun u q => Vform ε μ u q * Qform ε μ u q) (cutPair T μ f r ε)
    (by intro ω l; unfold cutPair cutQ; split <;> first | rfl | simp)
    hB (fun u q => by rw [norm_mul]; exact hv u q)
  have he := masked hb hr hf hε hε' (large T ε r)
    (fun u q => ‖Qform ε μ u q‖ ^ 2)
    (fun ω l => ‖cutQ T μ f r ε ω l‖ ^ 2)
    (by intro ω l; unfold cutQ; split <;> first | rfl | simp)
    hA (fun u q => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]; exact hq u q)
  have hs := masked hb hr hf hε hε' (large T ε r)
    (fun u q => (Qform ε μ u q) ^ 2)
    (fun ω l => (cutQ T μ f r ε ω l) ^ 2)
    (by intro ω l; unfold cutQ; split <;> first | rfl | simp)
    hA (fun u q => by rw [norm_pow,sq]; exact hq u q)
  exact ⟨Eventually.of_forall fun ω => ⟨hp.1 ω,he.1 ω⟩,hp.2,he.2,hs.2⟩

theorem raw_finite (hb : InfiniteVolumeBesselStatement T) (hr : 0 < R)
    (hf : IsTest x R f) (hε : 0 < ε) (hε' : ε ≤ 1) (a b : ℂ) (r : ℝ) :
    RawFinite T a b f r ε := by
  intro s
  obtain ⟨C,hC,hg⟩ := (controlS ε s).product (controlR ε a b)
  have hp := masked hb hr hf hε hε' (large T ε r)
    (fun u q => Sform ε s u q * Rform ε a b u q) (raw T a b f r ε s)
    (by
      intro ω l
      unfold raw residual
      by_cases h : T.IsActiveLabel ω l ∧ large T ε r l
      · rw [ite_eq_left h, ite_eq_left h]; rfl
      · rw [ite_eq_right h, ite_eq_right h, mul_zero])
    hC (fun u q => by rw [norm_mul]; exact hg u q)
  exact ⟨Eventually.of_forall hp.1,hp.2⟩

/-- Only convergence of the two cutoff pairings remains here. -/
def RawDecay (T : PeriodicTriangulation) : Prop :=
  ∀ ε, Microscopic ε → ∀ a b, Transports T ε a b → ∀ f, IsTest 0 3 f →
    ∀ s, Tendsto (fun i : ℝ × ℕ => rawMean T a b f i.1 (ε i.2) s) cutMesh (𝓝 0)

theorem cutoff_of_decay (hb : InfiniteVolumeBesselStatement T)
    (h : RawDecay T) : CutoffEstimates T := by
  intro e he a b ht f hf
  refine ⟨eventually_curry_iff.mpr (Eventually.of_forall fun r => ?_),h e he a b ht f hf⟩
  filter_upwards [he.2.2.eventually (gt_mem_nhds zero_lt_one)] with n hn
  exact ⟨finite_moments hb (by norm_num) hf (he.1 n) hn.le _ _,
    raw_finite hb (by norm_num) hf (he.1 n) hn.le _ _ _⟩

end
end CriticalCharts
