-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Compare

@[expose] public section

/-! # Mean-square estimates for a single test supported inside the cutoff scale
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation} {a b x μ : ℂ} {β s : ℝ} {g : ℂ → ℝ} {ε : ℕ → ℝ}

/-- Natural even moments in terms of the squared coefficient budget. -/
def Moment (T : PeriodicTriangulation) (q : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p : Patch T,
    (∫ ω, localMax p ω ^ (2*q) ∂T.critMeasure) ≤ C * budget p ^ q

theorem budget_nonneg (p : Patch T) : 0 ≤ budget p :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem fine_mesh (he : Microscopic ε) (hs : 0 < s)
    (hg : IsTest x s g) (hμ : ‖μ‖ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, ∀ᶠ n in atTop,
      ∃ p : Patch T, p.d = T.dMax ∧ p.x = x / (ε n : ℂ) ∧ p.R = 6*s/ε n ∧
        r ≤ p.R ∧ budget p ≤ B ∧
        ∀ ω l, weighted (T := T) p.w ω l = fieldQ T (ε n) μ g ω l := by
  obtain ⟨B,hB,h⟩ := small_mesh (T := T) hs hg hμ
  refine ⟨B,hB,fun r => ?_⟩
  have hsmall (c : ℝ) : ∀ᶠ n in atTop, c * ε n ≤ 6*s := by
    have hlim := he.2.2.const_mul c
    rw [mul_zero] at hlim
    exact (hlim.eventually (gt_mem_nhds (by positivity : 0 < 6*s))).mono fun _ h => h.le
  filter_upwards [hsmall r, hsmall (100*T.dMax), he.2.2.eventually (gt_mem_nhds zero_lt_one)]
    with n hr hd hn
  obtain ⟨p,hp,hx,hR,hb,hw⟩ := h _ (he.1 n) hn.le hd
  exact ⟨p,hp,hx,hR,by rw [hR]; exact (le_div_iff₀ (he.1 n)).mpr hr,hb,hw⟩

theorem count_tight (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (hrim : ComponentRimsStatement T) (tight : Tight T) (he : Microscopic ε)
    (hs : 0 < s) (hb : 100*s < β) (hg : IsTest x s g) (hμ : ‖μ‖ < 1)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ᶠ n in atTop,
      T.critMeasure {ω | K < (contributing T μ g β (ε n) ω).ncard} ≤ ENNReal.ofReal δ := by
  obtain ⟨K,r,_,ht⟩ := tight δ hδ
  obtain ⟨_,_,hf⟩ := fine_mesh (T := T) he hs hg hμ
  refine ⟨K,?_⟩
  filter_upwards [hf r] with n hn
  obtain ⟨p,hd,_,hR,hr,_,hw⟩ := hn
  refine le_trans (measure_mono_ae ?_) (ht p hd hr)
  filter_upwards [typical hc rsw] with ω hω
  exact count_many hrim hs hb (he.1 n) hR hw hω

theorem maximum_control (hrim : ComponentRimsStatement T) (he : Microscopic ε)
    (hs : 0 < s) (hb : 100*s < β) (hg : IsTest x s g)
    (hi : a.im = 0) (ha : a.re ≤ 0) (heq : a.re ^ 2 - a.re = ‖b‖ ^ 2)
    (hμ : ‖parameter a b‖ < 1) :
    ∀ᶠ n in atTop, ∀ ω, ∀ ξ : ℝ, 0 < ξ → ω ∉ (plane T (ε n) x s g).failure a b ξ →
      energy T (parameter a b) g β (ε n) ω ≤
        (contributing T (parameter a b) g β (ε n) ω).ncard * (2*ξ)^2 := by
  obtain ⟨_,_,hf⟩ := fine_mesh (T := T) he hs hg hμ
  filter_upwards [hf 0] with n hn
  obtain ⟨p,_,hx,hR,_,_,hw⟩ := hn
  intro ω ξ hξ hok
  let hfin := finite_contributing hw β ω
  rw [energy_sum hfin, Set.ncard_eq_toFinset_card _ hfin, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun l hl => ?_
  have h := hfin.mem_toFinset.mp hl
  have hlv := (live_leaves hrim hs hb (he.1 n) hR hw h).1
  rw [(cut_nonzero h).2.2]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (residual_bound hi ha heq hμ (reaches_plane (he.1 n) hs hx hR hlv) hok) _

theorem energy_second (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (hrim : ComponentRimsStatement T) (bessel : InfiniteVolumeBesselStatement T)
    (fourth : Moment T 2) (he : Microscopic ε)
    (hs : 0 < s) (hb : 100*s < β) (hg : IsTest x s g) (hμ : ‖μ‖ < 1) :
    ∃ D : ℝ, ∀ᶠ n in atTop,
      Integrable (energy T μ g β (ε n)) T.critMeasure ∧
      Integrable (fun ω => energy T μ g β (ε n) ω ^ 2) T.critMeasure ∧
      (∫ ω, energy T μ g β (ε n) ω ^ 2 ∂T.critMeasure) ≤ D := by
  obtain ⟨C,hC,hfour⟩ := fourth
  obtain ⟨B,_,hf⟩ := fine_mesh (T := T) he hs hg hμ
  refine ⟨C*B^2,?_⟩
  filter_upwards [hf 0, he.2.2.eventually (gt_mem_nhds zero_lt_one)] with n hn hn'
  obtain ⟨p,_,_,hR,_,hB,hw⟩ := hn
  have hi : Integrable (energy T μ g β (ε n)) T.critMeasure :=
    (finite_moments bessel hs hg (he.1 n) hn'.le μ β).2.2.1
  have hdom : ∀ᵐ ω ∂T.critMeasure, energy T μ g β (ε n) ω ^ 2 ≤ localMax p ω ^ 4 := by
    filter_upwards [typical hc rsw] with ω hω
    rw [show 4 = 2 * 2 by rfl, pow_mul]
    exact pow_le_pow_left₀ (energy_nonneg T _ _ _ _ _) (energy_max hrim hs hb (he.1 n) hR hw hω) _
  have h4 := local_integrable hc p (fun z => z ^ 4)
  have hi2 : Integrable (fun ω => energy T μ g β (ε n) ω ^ 2) T.critMeasure := by
    refine h4.mono' (hi.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hdom] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hω
  exact ⟨hi,hi2,(integral_mono_ae hi2 h4 hdom).trans
    ((hfour p).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (budget_nonneg p) hB _) hC.le))⟩

end
end FixedChart
