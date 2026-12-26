-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Finset

@[expose] public section

/-! # Finiteness, attainment, and locality of the maximal functional
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section
open BulkTransport.Dual

variable {T : PeriodicTriangulation}

theorem prob (T : PeriodicTriangulation) : IsProbabilityMeasure T.critMeasure := by
  unfold PeriodicTriangulation.critMeasure PeriodicTriangulation.percMeasure
  infer_instance

def frozen (p : Patch T) := T.ballVertsFinset p.x (p.R + 3*p.d)

theorem frozen_mem (hc : VertexCovered T) (p : Patch T) (v : T.V) :
    v ∈ frozen p ↔ ‖T.pos v - p.x‖ ≤ p.R + 3*p.d := by
  constructor
  · intro h
    unfold frozen PeriodicTriangulation.ballVertsFinset at h
    exact (Finset.mem_filter.mp h).2
  · obtain ⟨t, j, hj⟩ := hc v
    exact T.mem_ballVertsFinset_of_triVert _ _ hj

theorem typical (hc : VertexCovered T) (rsw : AllScalesRSWStatement T) :
    ∀ᵐ ω ∂T.critMeasure, FiniteClusters T ω := by
  have hbad := thm_prop_2_14_part1_as_finite_clusters T rsw
  apply ae_iff.mpr
  refine measure_mono_null ?_ hbad
  intro ω h
  by_contra hno
  apply h
  intro v
  have hnot : ¬ ∀ R : ℕ, ∃ (u : T.V) (p : T.G.Walk v u),
       (∀ z ∈ p.support, ω z = ω v) ∧ (R : ℝ) ≤ ‖T.pos u - T.pos v‖ :=
    fun hw => hno ⟨v, ω v, hw⟩
  obtain ⟨r, hr⟩ := not_forall.mp hnot
  refine (T.ballVertsFinset (T.pos v) r).finite_toSet.subset ?_
  rintro u ⟨w, hw⟩
  obtain ⟨t, j, hj⟩ := hc u
  apply T.mem_ballVertsFinset_of_triVert _ _ hj
  exact le_of_not_gt fun hlt => hr ⟨u,w,hw,hlt.le⟩

theorem cylinder_pos (s : Finset T.V) (ω : T.V → Bool) :
    0 < T.critMeasure.real {η | ∀ v ∈ s, η v = ω v} := by
  let A : Set (T.V → Bool) := {η | ∀ v ∈ s, η v = ω v}
  have hd : DependsOnFinset A s := by
    intro η ξ he
    exact ⟨fun h v hv => (he v hv).symm.trans (h v hv),
      fun h v hv => (he v hv).trans (h v hv)⟩
  change 0 < T.critMeasure.real A
  rw [PeriodicTriangulation.critMeasure, PeriodicTriangulation.percMeasure,
    infinitePi_bernoulli_real_eq_finBoolProb _ s A hd]
  unfold finBoolProb finBoolExp
  apply Finset.sum_pos'
  · intro f _
    exact mul_nonneg (prod_bitWeight_nonneg _ _ f) (by dsimp only; split <;> norm_num)
  · refine ⟨s.restrict ω, Finset.mem_univ _, ?_⟩
    have hm : extendFalse s (s.restrict ω) ∈ A := by
      intro v hv
      simp [extendFalse, hv, Finset.restrict]
    dsimp only
    rw [ite_eq_left hm, mul_one]
    apply Finset.prod_pos
    intro v _
    unfold bitWeight
    split <;> norm_num [PeriodicTriangulation.halfParam]

theorem exists_extension (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (p : Patch T) (ω : T.V → Bool) : ∃ η, Extends p ω η := by
  by_contra h
  have hzero : T.critMeasure {η | ∀ v ∈ frozen p, η v = ω v} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp (typical hc rsw))
    intro η he hfin
    exact h ⟨η,hfin,fun v hv => he v ((frozen_mem hc p v).mpr hv)⟩
  have hpos := cylinder_pos (T := T) (frozen p) ω
  simp [Measure.real, hzero] at hpos

theorem unique_tag {η : T.V → Bool} {t : T.F} {l k : T.Label}
    (hl : T.Zval η l t ≠ 0) (hk : T.Zval η k t ≠ 0) : l = k :=
  face_unique (active_of_Z hl).1 (active_of_Z hk).1 (active_of_Z hl).2 (active_of_Z hk).2

theorem contributing_card (p : Patch T) (η : T.V → Bool) (s : Finset T.Label)
    (hs : ∀ l ∈ s, weighted (T := T) p.w η l ≠ 0) : s.card ≤ p.w.support.card := by
  have h : ∀ l ∈ s, ∃ t ∈ p.w.support, T.Zval η l t ≠ 0 := by
    intro l hl
    by_contra! h
    apply hs l hl
    exact Finset.sum_eq_zero (fun t ht => by simp [h t ht])
  have : Nonempty T.F := ⟨T.fundFaces_nonempty.choose⟩
  choose! t ht hz using h
  exact Finset.card_le_card_of_injOn t ht (fun l hl k hk he => by
    apply unique_tag (hz l hl)
    rw [he]
    exact hz k hk)

private theorem finite_sums {I : Type} (A : Set ℝ) (hA : A.Finite) (n : ℕ) :
    {r | ∃ (s : Finset I) (f : I → ℝ), s.card ≤ n ∧
      (∀ i ∈ s, f i ∈ A) ∧ r = ∑ i ∈ s, f i}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton 0).subset ?_
    rintro r ⟨s,f,h,_,rfl⟩
    simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)]
  | succ n ih =>
    refine ((hA.prod ih).image (fun z => z.1 + z.2) |>.insert 0).subset ?_
    rintro r ⟨s,f,h,hf,rfl⟩
    rcases s.eq_empty_or_nonempty with he | ⟨i,hi⟩
    · simp [he]
    right
    refine ⟨(f i, ∑ j ∈ s.erase i, f j), ⟨hf i hi, s.erase i, f, ?_,
      fun j hj => hf j (Finset.mem_of_mem_erase hj), rfl⟩, Finset.add_sum_erase s f hi⟩
    rw [Finset.card_erase_of_mem hi]
    omega

/-- A tag at each of the finitely many weighted faces records three bits.
The label names themselves need not range over a countable space. -/
theorem finite_energies (p : Patch T) (ω : T.V → Bool) : (energies p ω).Finite := by
  let val (b : p.w.support → Fin 3 → Bool) :=
    ‖∑ t : p.w.support, p.w t * conj (∑ j : Fin 3, omega3 ^ j.val *
      (if b t j then (1 : ℂ) else 0))‖ ^ 2
  refine (finite_sums (I := T.Label) _ (Set.finite_range val) p.w.support.card).subset ?_
  rintro r ⟨η,_,s,_,rfl⟩
  let w := weighted (T := T) p.w η
  let a := s.filter (fun l => w l ≠ 0)
  refine ⟨a,fun l => ‖w l‖^2,contributing_card p η a (fun _ hl => (Finset.mem_filter.mp hl).2),
    ?_, (Finset.sum_subset (Finset.filter_subset _ s) ?_).symm⟩
  · intro l _
    refine ⟨fun t j => decide (T.IsActiveLabel η l ∧
      T.dualEdgeOfSpoke (t.val,j) ∉ l.1 ∧ (t.val,j) ∈ l.2), ?_⟩
    simp only [val, decide_eq_true_eq, w, weighted, Finset.univ_eq_attach]
    congr 2
    exact Finset.sum_attach p.w.support (fun t => p.w t * conj (T.Zval η l t))
  · intro l hl ha
    have he : w l = 0 := by by_contra he; exact ha (Finset.mem_filter.mpr ⟨hl,he⟩)
    change ‖w l‖^2 = 0
    simp [he]

theorem attained (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (p : Patch T) (ω : T.V → Bool) : (localMax p ω)^2 ∈ energies p ω := by
  obtain ⟨η,hη⟩ := exists_extension hc rsw p ω
  have h0 : 0 ∈ energies p ω := ⟨η,hη,∅,by simp, by simp⟩
  have hf := finite_energies p ω
  unfold localMax
  rw [Real.sq_sqrt (le_csSup hf.bddAbove h0)]
  exact Set.Nonempty.csSup_mem ⟨0,h0⟩ hf

theorem energy_le (p : Patch T) {ω : T.V → Bool} {r : ℝ} (hr : r ∈ energies p ω) :
    r ≤ localMax p ω ^ 2 := by
  have hn : 0 ≤ r := by
    obtain ⟨_,_,_,_,rfl⟩ := hr
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh := le_csSup (finite_energies p ω).bddAbove hr
  unfold localMax
  rwa [Real.sq_sqrt (hn.trans hh)]

theorem local_eq (hc : VertexCovered T) (p : Patch T) (ω ξ : T.V → Bool)
    (he : ∀ v ∈ frozen p, ω v = ξ v) : localMax p ω = localMax p ξ := by
  have h : Extends p ω = Extends p ξ := by
    ext η
    apply and_congr_right
    intro _
    exact ⟨fun hl v hv => (hl v hv).trans (he v ((frozen_mem hc p v).mpr hv)),
      fun hl v hv => (hl v hv).trans (he v ((frozen_mem hc p v).mpr hv)).symm⟩
  simp only [localMax, energies, h]

end
end FixedChart
