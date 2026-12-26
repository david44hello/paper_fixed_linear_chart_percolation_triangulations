-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Finite

@[expose] public section

/-! # Deterministic subdivision and its arm-restricted variant
Sections 4 and 5, version 1. -/

set_option autoImplicit false

open BulkTransport PercolationRSW
open scoped ComplexConjugate Classical

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation} {n : ℕ}

/-- Expand all weights over a common finite set of faces before
interchanging the face and child sums. -/
private theorem weighted_subdivide (p : Patch T) (c : Fin n → Patch T)
    (hw : ∀ t, ∑ i, (c i).w t = p.w t)
    (η : T.V → Bool) (l : T.Label) :
    weighted (T := T) p.w η l =
      ∑ i, weighted (T := T) (c i).w η l := by
  let S : Finset T.F :=
    p.w.support ∪ Finset.univ.biUnion (fun i : Fin n => (c i).w.support)
  have expand (w : T.F →₀ ℂ) (hs : w.support ⊆ S) :
      weighted (T := T) w η l =
        ∑ t ∈ S, w t * conj (T.Zval η l t) := by
    unfold weighted
    refine Finset.sum_subset hs ?_
    intro t _ ht
    have hz : w t = 0 := by
      by_contra hne
      exact ht (Finsupp.mem_support_iff.mpr hne)
    rw [hz, zero_mul]
  have hp : p.w.support ⊆ S := by
    intro t ht
    exact Finset.mem_union.mpr (Or.inl ht)
  have hc (i : Fin n) : (c i).w.support ⊆ S := by
    intro t ht
    exact Finset.mem_union.mpr (Or.inr
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ht⟩))
  calc
    weighted (T := T) p.w η l =
        ∑ t ∈ S, p.w t * conj (T.Zval η l t) := expand p.w hp
    _ = ∑ t ∈ S, ∑ i, (c i).w t * conj (T.Zval η l t) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← hw t, Finset.sum_mul]
    _ = ∑ i, ∑ t ∈ S, (c i).w t * conj (T.Zval η l t) :=
      Finset.sum_comm
    _ = ∑ i, weighted (T := T) (c i).w η l :=
      Finset.sum_congr rfl fun i _ => (expand (c i).w (hc i)).symm

/-- The triangle inequality on a finite set of labels, with upper
bounds for the individual Euclidean norms. -/
private theorem finite_triangle {ι : Type} (s : Finset ι)
    (f : ι → ℂ) (g : Fin n → ι → ℂ) (a : ℝ) (b : Fin n → ℝ)
    (hsum : ∀ l, f l = ∑ i, g i l)
    (ha : a ^ 2 = ∑ l ∈ s, ‖f l‖ ^ 2)
    (hb : ∀ i, 0 ≤ b i ∧ (∑ l ∈ s, ‖g i l‖ ^ 2) ≤ b i ^ 2) :
    a ≤ ∑ i, b i := by
  rcases le_or_gt a 0 with h | h
  · exact h.trans (Finset.sum_nonneg fun i _ => (hb i).1)
  apply le_of_mul_le_mul_right _ h
  calc
    a * a = ∑ l ∈ s, ‖f l‖ ^ 2 := by rw [← pow_two, ha]
    _ ≤ ∑ l ∈ s, ∑ i, ‖g i l‖ * ‖f l‖ := by
      refine Finset.sum_le_sum fun l _ => ?_
      have hn : ‖f l‖ ≤ ∑ i, ‖g i l‖ := by
        rw [hsum l]
        exact norm_sum_le _ _
      rw [pow_two, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)
    _ = ∑ i, ∑ l ∈ s, ‖g i l‖ * ‖f l‖ := Finset.sum_comm
    _ ≤ ∑ i, b i * a := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine le_of_sq_le_sq ?_ (mul_nonneg (hb i).1 h.le)
      refine (Finset.sum_mul_sq_le_sq_mul_sq s
        (fun l => ‖g i l‖) (fun l => ‖f l‖)).trans ?_
      rw [← ha, mul_pow]
      exact mul_le_mul_of_nonneg_right (hb i).2 (sq_nonneg a)
    _ = (∑ i, b i) * a := by rw [Finset.sum_mul]

/-- A parent extension agrees with the frozen child sample, and a
vertex witnessing departure from the parent double disk also witnesses
departure from the child double disk. -/
private theorem child_energy_le (p q : Patch T) (ω η : T.V → Bool)
    (hd : q.d = p.d) (hx : ‖q.x - p.x‖ ≤ p.R / 3)
    (hR : q.R ≤ p.R / 20) (hη : Extends p ω η)
    (s : Finset T.Label) (hs : ∀ l ∈ s, Leaves p η l) :
    (∑ l ∈ s, ‖weighted (T := T) q.w η l‖ ^ 2) ≤ localMax q ω ^ 2 := by
  have hp : 0 ≤ p.R := by
    linarith only [hx, norm_nonneg (q.x - p.x)]
  have htri (v : T.V) :
      ‖T.pos v - p.x‖ ≤ ‖T.pos v - q.x‖ + ‖q.x - p.x‖ := by
    simpa only [dist_eq_norm] using dist_triangle (T.pos v) q.x p.x
  apply energy_le q (ω := ω)
  refine ⟨η, ⟨hη.1, ?_⟩, s, ?_, rfl⟩
  · intro v hv
    apply hη.2 v
    linarith only [htri v, hv, hd, hx, hR, hp]
  · intro l hl
    obtain ⟨b, P, hP, v, hv, hfar⟩ := hs l hl
    refine ⟨b, P, hP, v, hv, ?_⟩
    linarith only [htri v, hfar, hx, hR, hp]

/-- Arm-restricted subdivision. Each flag is required whenever its
child contributes to a rim leaving the parent double disk in an
admissible parent extension. -/
theorem subdivide (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (p : Patch T) (c : Fin n → Patch T) (ω : T.V → Bool)
    (hd : ∀ i, (c i).d = p.d)
    (hx : ∀ i, ‖(c i).x - p.x‖ ≤ p.R / 3)
    (hR : ∀ i, (c i).R ≤ p.R / 20)
    (hw : ∀ t, ∑ i, (c i).w t = p.w t)
    (A : Fin n → Prop)
    (hA : ∀ i η l, Extends p ω η → Leaves p η l →
      weighted (T := T) (c i).w η l ≠ 0 → A i) :
    localMax p ω ≤ ∑ i, if A i then localMax (c i) ω else 0 := by
  obtain ⟨η, hη, s, hs, he⟩ := attained hc rsw p ω
  let m (i : Fin n) := if A i then localMax (c i) ω else 0
  have hm (i : Fin n) :
      0 ≤ m i ∧
        (∑ l ∈ s, ‖weighted (T := T) (c i).w η l‖ ^ 2) ≤ m i ^ 2 := by
    unfold m
    by_cases hi : A i
    · rw [ite_eq_left hi]
      exact ⟨Real.sqrt_nonneg _,
        child_energy_le p (c i) ω η (hd i) (hx i) (hR i) hη s hs⟩
    · rw [ite_eq_right hi]
      refine ⟨le_rfl, le_trans ?_ (sq_nonneg _)⟩
      refine le_of_eq (Finset.sum_eq_zero fun l hl => ?_)
      have hz : weighted (T := T) (c i).w η l = 0 := by
        by_contra hne
        exact hi (hA i η l hη (hs l hl) hne)
      simp [hz]
  exact finite_triangle s (weighted (T := T) p.w η)
    (fun i => weighted (T := T) (c i).w η)
    (localMax p ω) m (weighted_subdivide p c hw η) he hm

/-- Ordinary deterministic subdivision, obtained by taking every
child flag to be true. -/
theorem subdivide_all (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (p : Patch T) (c : Fin n → Patch T) (ω : T.V → Bool)
    (hd : ∀ i, (c i).d = p.d)
    (hx : ∀ i, ‖(c i).x - p.x‖ ≤ p.R / 3)
    (hR : ∀ i, (c i).R ≤ p.R / 20)
    (hw : ∀ t, ∑ i, (c i).w t = p.w t) :
    localMax p ω ≤ ∑ i, localMax (c i) ω := by
  simpa only [ite_true] using
    subdivide hc rsw p c ω hd hx hR hw (fun _ => True)
      (fun _ _ _ _ _ _ => True.intro)

end
end FixedChart
