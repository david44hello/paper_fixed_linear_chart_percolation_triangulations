-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Annulus
public import PercolationRSW.MainStatements

@[expose] public section

/-!
# Exponential tails for one-color annular packings

Section 4, version 1.
-/

set_option autoImplicit false

open MeasureTheory PercolationRSW SimpleGraph
open PercolationRSW.Menger (PathFromTo HasDisjointPaths)
open scoped Classical

namespace FixedChart
noncomputable section
namespace RingCount

variable {T : PeriodicTriangulation}

/-- The packing threshold is equivalent to the existence of a family
of the prescribed number of vertex-disjoint crossings. -/
theorem le_packing_iff (p : Patch T) (c : Bool) (ω : T.V → Bool) (k : ℕ) :
    k ≤ packing p c ω ↔
      HasDisjointPaths (graph p c ω) (inner p) (outer p) k := by
  rw [packing, Count.hasDisjointPaths_iff_le_max]

/-- Changing colors away from a walk preserves its entire vertex list. -/
private theorem recolor_walk {p : Patch T} {c : Bool} {ω ξ : T.V → Bool}
    {a b : ↥(ring p)} (w : (graph p c ω).Walk a b)
    (he : ∀ z ∈ w.support, ξ z.val = ω z.val) :
    ∃ q : (graph p c ξ).Walk a b, q.support = w.support := by
  revert he
  induction w with
  | nil =>
    intro _
    exact ⟨Walk.nil, rfl⟩
  | @cons a b d hab w ih =>
    intro he
    have ha : ξ a.val = ω a.val :=
      he a (Walk.start_mem_support (Walk.cons hab w))
    have ht : ∀ z ∈ w.support, ξ z.val = ω z.val :=
      fun z hz => he z (List.mem_cons_of_mem a hz)
    have hb : ξ b.val = ω b.val := ht b (Walk.start_mem_support w)
    have hab' : (graph p c ξ).Adj a b := by
      change T.G.Adj a.val b.val ∧ ξ a.val = c ∧ ξ b.val = c
      rw [ha, hb]
      exact hab
    obtain ⟨q, hq⟩ := ih ht
    refine ⟨Walk.cons hab' q, ?_⟩
    simp only [Walk.support_cons, hq]

/-- Agreement on the supports of a disjoint family suffices to retain
its packing lower bound. Loop erasure only decreases the supports. -/
private theorem packing_of_agreement {p : Patch T} {c : Bool}
    {ω ξ : T.V → Bool} {k : ℕ}
    (P : Fin k → PathFromTo (graph p c ω) (inner p) (outer p))
    (hP : Pairwise fun i j =>
      Disjoint {z | z ∈ (P i).walk.support} {z | z ∈ (P j).walk.support})
    (he : ∀ i, ∀ z ∈ (P i).walk.support, ξ z.val = ω z.val) :
    k ≤ packing p c ξ := by
  have hex : ∀ i : Fin k,
      ∃ Q : PathFromTo (graph p c ξ) (inner p) (outer p),
        ∀ z ∈ Q.walk.support, z ∈ (P i).walk.support := by
    intro i
    obtain ⟨w, hw⟩ := recolor_walk (P i).walk (he i)
    refine ⟨⟨(P i).first, (P i).last, w.bypass, w.bypass_isPath,
      (P i).first_mem, (P i).last_mem⟩, ?_⟩
    intro z hz
    rw [← hw]
    exact w.support_bypass_subset_support hz
  choose Q hQ using hex
  refine (le_packing_iff p c ξ k).mpr ⟨Q, ?_⟩
  intro i j hij
  rw [Set.disjoint_left]
  intro z hzi hzj
  exact Set.disjoint_left.mp (hP hij) (hQ i z hzi) (hQ j z hzj)

/-- Split off the path indexed by zero. Its ambient vertex support
witnesses one crossing, and the rest of the ring witnesses the
crossings indexed by successors. -/
theorem packing_succ_subset_disjointOccur (p : Patch T) (c : Bool) (k : ℕ) :
    {ω | k + 1 ≤ packing p c ω} ⊆
      disjointOccur {ω | 1 ≤ packing p c ω} {ω | k ≤ packing p c ω} := by
  intro ω hω
  obtain ⟨P, hP⟩ := (le_packing_iff p c ω (k + 1)).mp hω
  let K : Finset T.V := (P 0).walk.support.toFinset.image Subtype.val
  have hK (z : ↥(ring p)) : z.val ∈ K ↔ z ∈ (P 0).walk.support := by
    constructor
    · intro hz
      obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hz
      have hyz : y = z := Subtype.ext he
      subst y
      exact List.mem_toFinset.mp hy
    · intro hz
      exact Finset.mem_image.mpr ⟨z, List.mem_toFinset.mpr hz, rfl⟩
  refine ⟨K, ring p \ K, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro v hv hv'
    exact (Finset.mem_sdiff.mp hv').2 hv
  · intro ξ he
    refine packing_of_agreement (p := p) (c := c) (ω := ω) (ξ := ξ)
      (fun _ : Fin 1 => P 0) ?_ ?_
    · intro i j hij
      exact (hij (Subsingleton.elim i j)).elim
    · intro i z hz
      exact he z.val ((hK z).mpr hz)
  · intro ξ he
    refine packing_of_agreement (p := p) (c := c) (ω := ω) (ξ := ξ)
      (fun i : Fin k => P i.succ) ?_ ?_
    · intro i j hij
      have hne : i.succ ≠ j.succ := by
        intro heq
        exact hij (Fin.ext (Nat.succ.inj (congrArg Fin.val heq)))
      exact hP hne
    · intro i z hz
      apply he
      refine Finset.mem_sdiff.mpr ⟨z.property, ?_⟩
      intro hzK
      have hne : i.succ ≠ 0 := ne_of_gt (Fin.succ_pos i)
      exact Set.disjoint_left.mp (hP hne) hz ((hK z).mp hzK)

/-- Every packing threshold depends only on the colors of the ring. -/
theorem dependsOnFinset_packing (p : Patch T) (c : Bool) (k : ℕ) :
    DependsOnFinset {ω | k ≤ packing p c ω} (ring p) := by
  intro ω ξ he
  change k ≤ packing p c ω ↔ k ≤ packing p c ξ
  rw [packing_eq p c he]

/-- Reimer iteration bounds the packing tail by the corresponding
power of the probability of at least one crossing. -/
theorem packing_bk (bk : ReimerInequality T PeriodicTriangulation.halfParam)
    (p : Patch T) (c : Bool) (k : ℕ) :
    T.critMeasure.real {ω | k ≤ packing p c ω} ≤
      (T.critMeasure.real {ω | 1 ≤ packing p c ω}) ^ k := by
  haveI : IsProbabilityMeasure T.critMeasure := FixedChart.prob T
  let E : ℕ → Set (T.V → Bool) := fun n => {ω | n ≤ packing p c ω}
  have hd : ∀ n, DependsOnFinset (E n) (ring p) :=
    fun n => dependsOnFinset_packing p c n
  change T.critMeasure.real (E k) ≤ (T.critMeasure.real (E 1)) ^ k
  induction k with
  | zero =>
    rw [pow_zero]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  | succ k ih =>
    calc
      T.critMeasure.real (E (k + 1)) ≤
          T.critMeasure.real (disjointOccur (E 1) (E k)) :=
        measureReal_mono (packing_succ_subset_disjointOccur p c k)
      _ ≤ T.critMeasure.real (E 1) * T.critMeasure.real (E k) :=
        bk (E 1) (E k) (ring p) (hd 1) (hd k)
      _ ≤ T.critMeasure.real (E 1) * (T.critMeasure.real (E 1)) ^ k :=
        mul_le_mul_of_nonneg_left ih ENNReal.toReal_nonneg
      _ = (T.critMeasure.real (E 1)) ^ (k + 1) :=
        (pow_succ' _ _).symm

/-- Project a ring walk to the ambient graph. A nontrivial crossing
gets its initial color from its first edge. The alternative initial
color hypothesis also covers the empty suffix in the induction. -/
private theorem project_walk {p : Patch T} {c : Bool} {ω : T.V → Bool}
    {a b : ↥(ring p)} (w : (graph p c ω).Walk a b)
    (hstart : ω a.val = c ∨ a ≠ b) :
    ∃ q : T.G.Walk a.val b.val, ∀ z ∈ q.support, ω z = c := by
  revert hstart
  induction w with
  | @nil a =>
    intro hstart
    refine ⟨Walk.nil, ?_⟩
    intro z hz
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst z
    exact hstart.resolve_right (fun hne => hne rfl)
  | @cons a b d hab w ih =>
    intro _
    change T.G.Adj a.val b.val ∧ ω a.val = c ∧ ω b.val = c at hab
    obtain ⟨q, hq⟩ := ih (Or.inl hab.2.2)
    refine ⟨Walk.cons hab.1 q, ?_⟩
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hab.2.1
    · exact hq z hz

/-- A crossing of the finite ring yields a bulk arm with room on both
sides for the opposite-color circuit. -/
theorem packing_one_subset_arm (p : Patch T) (c : Bool) :
    {ω | 1 ≤ packing p c ω} ⊆
      armEvent T (fun _ : Fin 1 => c) p.x (38*p.R/100) (88*p.R/100) := by
  intro ω hω
  obtain ⟨P, _⟩ := (le_packing_iff p c ω 1).mp hω
  let Q := P 0
  have hR := radius_pos p
  have hin : ‖T.pos Q.first.val - p.x‖ ≤ 37*p.R/100 := Q.first_mem
  have hout : 89*p.R/100 ≤ ‖T.pos Q.last.val - p.x‖ := Q.last_mem
  have hne : Q.first ≠ Q.last := by
    intro he
    rw [he] at hin
    linarith only [hin, hout, hR]
  obtain ⟨w, hw⟩ := project_walk Q.walk (Or.inr hne)
  have hsep : 38*p.R/100 < 88*p.R/100 := by
    linarith only [hR]
  obtain ⟨l, hl⟩ := exists_arm_of_monochromatic_walk T Set.univ c p.x hsep ω w
    (fun z hz => ⟨hw z hz, Set.mem_univ _⟩)
    (by linarith only [hin, hR]) (by linarith only [hout, hR])
  refine ⟨fun _ => l, 0, fun _ => hl, ?_, ?_⟩
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  · intro i j hij
    exfalso
    omega

/-- A circuit of the opposite color at radii `0.40 R` and `0.80 R`
blocks every crossing of the finite annular graph. -/
theorem packing_one_disjoint_circuit (p : Patch T) (c : Bool) :
    Disjoint {ω | 1 ≤ packing p c ω}
      (AnnulusCircuitEvent T (!c) p.x (40*p.R/100) (2*(40*p.R/100))) := by
  have hblock :
      Disjoint (armEvent T (fun _ : Fin 1 => c) p.x (38*p.R/100) (88*p.R/100))
        (AnnulusCircuitEvent T (!c) p.x (40*p.R/100) (2*(40*p.R/100))) := by
    apply disjoint_arm_annulusCircuit T c p.x
    · linarith only [p.edges, p.size, radius_pos p]
    · linarith only [p.edges, p.size, radius_pos p]
  rw [Set.disjoint_left]
  intro ω hω hcirc
  exact Set.disjoint_left.mp hblock (packing_one_subset_arm p c hω) hcirc

/-- The exponential one-color packing estimate, uniform in the patch
and in the choice of color once the radius exceeds the RSW threshold. -/
theorem packing_tail {T : PeriodicTriangulation} (rsw : AllScalesRSWStatement T)
    (bk : ReimerInequality T PeriodicTriangulation.halfParam) :
    ∃ r a : ℝ, 0 < r ∧ 0 < a ∧ a < 1 ∧ ∀ (p : Patch T), r ≤ p.R → ∀ (c : Bool) (k : ℕ),
    T.critMeasure.real {ω | k ≤ packing p c ω} ≤ a^k := by
  obtain ⟨_, r₀, δ, _, _, _, hδ, hδ₁, hcirc⟩ := rsw
  refine ⟨max 1 (15 * r₀ 7 / 2), 1 - δ,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    sub_pos.mpr hδ₁, by linarith only [hδ], ?_⟩
  intro p hp c k
  let s : ℝ := 40*p.R/100
  have hs : 3 * r₀ 7 ≤ s := by
    have hscale : 15 * r₀ 7 / 2 ≤ p.R :=
      (le_max_right (1 : ℝ) _).trans hp
    dsimp only [s]
    linarith only [hscale]
  have hblock : Disjoint {ω | 1 ≤ packing p c ω}
      (AnnulusCircuitEvent T (!c) p.x s (2*s)) :=
    packing_one_disjoint_circuit p c
  have h₁ : T.critMeasure.real {ω | 1 ≤ packing p c ω} ≤ 1 - δ := by
    have h := prob_le_pow_of_disjoint_blocking_events T
      PeriodicTriangulation.halfParam (k := 1)
      (fun _ => AnnulusCircuitEvent T (!c) p.x s (2*s))
      (fun _ => T.annulusVertsFinset p.x s (2*s))
      (A := {ω | 1 ≤ packing p c ω}) (c_circ := δ)
      (fun _ => dependsOnFinset_annulusCircuit T (!c) p.x s (2*s))
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)
      (fun _ => hcirc (!c) p.x s hs)
      (fun _ => hblock)
    rw [pow_one] at h
    exact h
  exact (packing_bk bk p c k).trans
    (pow_le_pow_left₀ ENNReal.toReal_nonneg h₁ k)

end RingCount
end
end FixedChart
