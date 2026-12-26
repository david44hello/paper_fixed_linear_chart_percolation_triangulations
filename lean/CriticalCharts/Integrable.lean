module
public import CriticalCharts.Measurable
public import CriticalCharts.Residual

@[expose] public section

/-! # Dominating quadratic statistics with the two Bessel energies
Version 1. Deterministic label masks need no measurability structure
on the full label type. -/

open PercolationRSW BulkTransport MeasureTheory Filter
open scoped ComplexConjugate Classical Topology

namespace CriticalCharts
noncomputable section

variable {T : PeriodicTriangulation} {E : Type}
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [CompleteSpace E] [SecondCountableTopology E]

/-- Summability is pointwise. Integrability follows from domination by
the two full, uncut quadratic energies at deterministic weights g. -/
theorem quadratic_statistic (hb : InfiniteVolumeBesselStatement T)
    {s : Finset T.F} {g : T.F → ℂ} (hg : ∀ t ∉ s, g t = 0)
    (G : T.Label → ℂ → ℂ → E) {C : ℝ}
    (hG : ∀ l u q, ‖G l u q‖ ≤ C * (‖u‖ ^ 2 + ‖q‖ ^ 2)) :
    (∀ ω, Summable fun l => G l (T.UfieldInf g ω l) (T.QfieldInf g ω l)) ∧
    Integrable (fun ω => ∑' l, G l (T.UfieldInf g ω l) (T.QfieldInf g ω l)) T.critMeasure := by
  have hz (l) : G l 0 0 = 0 := norm_le_zero_iff.mp (by simpa using hG l 0 0)
  have hfin (ω : T.V → Bool) := Dual.field_support hg ω
  constructor
  · intro ω
    obtain ⟨A,hA⟩ := hfin ω
    exact summable_of_ne_finset_zero (s := A) fun l hl => by
      rw [(hA l hl).1,(hA l hl).2,hz]
  · obtain ⟨hu,hq⟩ := plane_integrable_parts hb hg
    apply ((hu.add hq).const_mul C).mono' (sum_measurable T g G hz).aestronglyMeasurable
    filter_upwards with ω
    obtain ⟨A,hA⟩ := hfin ω
    simp only [Pi.add_apply]
    rw [tsum_eq_sum (s := A) (fun l hl => by simp [(hA l hl).1,(hA l hl).2,hz]),
      tsum_eq_sum (s := A) (fun l hl => by simp [(hA l hl).1]),
      tsum_eq_sum (s := A) (fun l hl => by simp [(hA l hl).2]),
      ← Finset.sum_add_distrib, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hG l _ _)

/-- An elementary norm bound, stable under conjugation and linear combinations. -/
def Controlled (F : ℂ → ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u q, ‖F u q‖ ≤ C * (‖u‖ + ‖q‖)

theorem u_control : Controlled (fun u _ => u) :=
  ⟨1,zero_le_one,fun u q => by simp⟩

theorem q_control : Controlled (fun _ q => q) :=
  ⟨1,zero_le_one,fun u q => by simp⟩

variable {F G : ℂ → ℂ → ℂ}

theorem Controlled.add (hf : Controlled F) (hg : Controlled G) :
    Controlled (fun u q => F u q + G u q) := by
  obtain ⟨A,ha,hf⟩ := hf
  obtain ⟨B,hb,hg⟩ := hg
  refine ⟨A+B,add_nonneg ha hb,fun u q => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf u q) (hg u q))

theorem Controlled.sub (hf : Controlled F) (hg : Controlled G) :
    Controlled (fun u q => F u q - G u q) := by
  obtain ⟨A,ha,hf⟩ := hf
  obtain ⟨B,hb,hg⟩ := hg
  refine ⟨A+B,add_nonneg ha hb,fun u q => ?_⟩
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hf u q) (hg u q))

theorem Controlled.mul (hf : Controlled F) (a : ℂ) :
    Controlled (fun u q => a * F u q) := by
  obtain ⟨A,ha,hf⟩ := hf
  refine ⟨‖a‖*A,by positivity,fun u q => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf u q) (norm_nonneg _)

theorem Controlled.star (hf : Controlled F) :
    Controlled (fun u q => conj (F u q)) := by
  obtain ⟨A,ha,hf⟩ := hf
  exact ⟨A,ha,fun u q => by simpa only [Complex.norm_conj] using hf u q⟩

theorem Controlled.product (hf : Controlled F) (hg : Controlled G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u q, ‖F u q‖ * ‖G u q‖ ≤ C * (‖u‖^2 + ‖q‖^2) := by
  obtain ⟨A,ha,hf⟩ := hf
  obtain ⟨B,hb,hg⟩ := hg
  refine ⟨A*B*2,by positivity,fun u q => ?_⟩
  apply (mul_le_mul (hf u q) (hg u q) (norm_nonneg _) (by positivity)).trans
  rw [mul_mul_mul_comm, ← sq, mul_assoc (A*B)]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖u‖-‖q‖)]) (by positivity)

end
end CriticalCharts
