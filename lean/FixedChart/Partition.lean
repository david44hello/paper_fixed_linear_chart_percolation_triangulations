-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import Mathlib
public import FixedChart.Defs

@[expose] public section

set_option autoImplicit false

open BulkTransport
open scoped ContDiff

namespace FixedChart
noncomputable section

private theorem test_mul_smooth {x : ℂ} {R : ℝ} {u v : ℂ → ℝ}
    (hu : IsTest x R u) (hv : ContDiff ℝ ∞ v) :
    IsTest x R (fun z => u z * v z) := by
  have hsub : Function.support (fun z => u z * v z) ⊆ Function.support u := by
    intro z hz
    change u z * v z ≠ 0 at hz
    change u z ≠ 0
    intro h
    exact hz (by rw [h, zero_mul])
  have hts : tsupport (fun z => u z * v z) ⊆ tsupport u := closure_mono hsub
  have hK : IsCompact (tsupport u) := hu.2.1
  have hclosed : IsClosed (tsupport (fun z => u z * v z)) := isClosed_closure
  exact ⟨hu.1.mul hv, hK.of_isClosed_subset hclosed hts, hts.trans hu.2.2⟩

/-- The finite smooth decomposition into small disks used in Proposition 6.1. -/
theorem partition_test {x : ℂ} {R : ℝ} {f : ℂ → ℝ} (hf : IsTest x R f)
    {s : ℝ} (hs : 0 < s) :
    ∃ (n : ℕ) (y : Fin n → ℂ) (g : Fin n → ℂ → ℝ),
      (∀ i, IsTest (y i) s (g i)) ∧ ∀ z, f z = ∑ i, g i z := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : Finset ℂ,
      ∀ z, f z ≠ 0 → ∃ a ∈ t, z ∈ Metric.ball a (s / 3) := by
    have hK : IsCompact (tsupport f) := hf.2.1
    have hcover : tsupport f ⊆ ⋃ a : ℂ, Metric.ball a (s / 3) := by
      intro z _
      exact Set.mem_iUnion.mpr ⟨z, Metric.mem_ball_self (by positivity)⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover
      (fun a : ℂ => Metric.ball a (s / 3)) (fun _ => Metric.isOpen_ball) hcover
    refine ⟨t, fun z hz => ?_⟩
    obtain ⟨a, ha, hza⟩ := Set.mem_iUnion₂.mp (ht (subset_tsupport f hz))
    exact ⟨a, ha, hza⟩
  induction t using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨0, fun _ => 0, fun _ _ => 0, fun i => Fin.elim0 i, ?_⟩
    intro z
    have hz : f z = 0 := by
      by_contra hn
      obtain ⟨a, ha, _⟩ := ht z hn
      exact Finset.notMem_empty a ha
    simp [hz]
  | @insert a t _ ih =>
    let b : ContDiffBump a := ⟨s / 3, s / 2, by positivity, by linarith⟩
    have hb : IsTest a s b := by
      refine ⟨b.contDiff, b.hasCompactSupport, ?_⟩
      rw [b.tsupport_eq]
      exact Metric.closedBall_subset_ball (show s / 2 < s by linarith)
    let r : ℂ → ℝ := fun z => f z * (1 - b z)
    have hd : ContDiff ℝ ∞ (fun z : ℂ => 1 - b z) :=
      contDiff_const.sub b.contDiff
    have hr : IsTest x R r := test_mul_smooth hf hd
    have hrest : ∀ z, r z ≠ 0 → ∃ c ∈ t, z ∈ Metric.ball c (s / 3) := by
      intro z hz
      have hn : f z ≠ 0 := by
        intro h
        exact hz (by simp [r, h])
      obtain ⟨c, hc, hzc⟩ := ht z hn
      rcases Finset.mem_insert.mp hc with h | h
      · subst c
        have hone : b z = 1 :=
          b.one_of_mem_closedBall (Metric.ball_subset_closedBall hzc)
        exact (hz (by simp [r, hone])).elim
      · exact ⟨c, h, hzc⟩
    obtain ⟨n, y, g, hg, hsum⟩ := ih (f := r) hr hrest
    refine ⟨n + 1, Fin.cons a y, Fin.cons (fun z : ℂ => b z * f z) g, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa only [Fin.cons_zero] using test_mul_smooth hb hf.1
      · intro j
        simpa only [Fin.cons_succ] using hg j
    · intro z
      calc
        f z = b z * f z + r z := by
          dsimp [r]
          ring
        _ = _ := by
          simp only [hsum z, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

end
end FixedChart
