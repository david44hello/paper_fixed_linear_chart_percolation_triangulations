-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Rectangle

@[expose] public section

/-! # Loop erasure for clipped strips and half-plane arms
Version 1. -/

set_option autoImplicit false

open PercolationRSW SimpleGraph
open scoped Classical

namespace FixedChart
noncomputable section
namespace Collar

section Steps

variable {V : Type*} {G : SimpleGraph V} {a b c x y : V}

/-- Prepending an edge adds exactly its directed step. -/
private theorem step_cons_iff (e : G.Adj a b) (p : G.Walk b c) :
    Count.UsesStep (Walk.cons e p).support x y ↔
      (a = x ∧ b = y) ∨ Count.UsesStep p.support x y := by
  rw [Walk.support_cons]
  constructor
  · rintro ⟨l, r, he⟩
    cases l with
    | nil =>
      change a :: p.support = x :: y :: r at he
      have hp : p.support = b :: p.support.tail := by
        cases p <;> rfl
      rw [hp] at he
      exact Or.inl ⟨(List.cons.inj he).1,
        (List.cons.inj (List.cons.inj he).2).1⟩
    | cons z l =>
      change a :: p.support = z :: (l ++ (x :: y :: r)) at he
      exact Or.inr ⟨l, r, (List.cons.inj he).2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨l, r, he⟩)
    · refine ⟨[], p.support.tail, ?_⟩
      cases p <;> rfl
    · exact ⟨a :: l, r, congrArg (List.cons a) he⟩

/-- Every directed step of the second walk survives concatenation. -/
private theorem step_append_right (p : G.Walk a b) :
    ∀ q : G.Walk b c, Count.UsesStep q.support x y →
      Count.UsesStep (p.append q).support x y := by
  induction p with
  | nil =>
    intro q h
    exact h
  | cons e p ih =>
    intro q h
    exact (step_cons_iff e (p.append q)).mpr (Or.inr (ih q h))

variable [DecidableEq V]

/-- Dropping a prefix preserves the orientation of every remaining step. -/
private theorem step_of_dropUntil (p : G.Walk a b) (hc : c ∈ p.support)
    (h : Count.UsesStep (p.dropUntil c hc).support x y) :
    Count.UsesStep p.support x y := by
  have ht := step_append_right (p.takeUntil c hc) (p.dropUntil c hc) h
  rw [p.take_spec hc] at ht
  exact ht

/-- Loop erasure retains only directed steps of the original walk. -/
theorem step_of_bypass (p : G.Walk a b)
    (h : Count.UsesStep p.bypass.support x y) :
    Count.UsesStep p.support x y := by
  revert h
  induction p with
  | nil =>
    intro h
    exact h
  | @cons a b c e p ih =>
    intro h
    apply (step_cons_iff e p).mpr
    by_cases ha : a ∈ p.bypass.support
    · simp only [Walk.bypass, dite_eq_left ha] at h
      exact Or.inr (ih (step_of_dropUntil p.bypass ha h))
    · simp only [Walk.bypass, dite_eq_right ha] at h
      exact ((step_cons_iff e p.bypass).mp h).imp_right ih

/-- Every constraint on directed steps is inherited by loop erasure. -/
theorem safe_bypass (p : G.Walk a b) {R : V → V → Prop}
    (hsafe : ∀ u v, Count.UsesStep p.support u v → R u v) :
    ∀ u v, Count.UsesStep p.bypass.support u v → R u v :=
  fun u v h => hsafe u v (step_of_bypass p h)

end Steps

/-- Erase loops in a clipped strip while keeping both directed ports
and the chosen contact with the outer circle. -/
theorem simple_strip {T : PeriodicTriangulation} {n : ℂ} {r s : ℝ}
    (w : Strip T n r s) :
    ∃ q : Strip T n r s, q.path.IsPath ∧ q.path.support ⊆ w.path.support ∧
      q.contact = w.contact ∧ (∀ b, q.port b = w.port b) := by
  let q : Strip T n r s :=
    { w with
      path := w.path.bypass
      inside := fun v hv => w.inside v (w.path.support_bypass_subset_support hv)
      safe := safe_bypass w.path (R := fun u v => ¬ dips T r u v) w.safe }
  exact ⟨q, w.path.bypass_isPath, w.path.support_bypass_subset_support,
    rfl, fun _ => rfl⟩

/-- Erase loops in an arm while keeping its initial vertex, final
crossing edge and chosen contact with the outer circle. -/
theorem simple_arm {T : PeriodicTriangulation} {n : ℂ} {r s : ℝ}
    (w : Arm T n r s) :
    ∃ q : Arm T n r s, q.path.IsPath ∧ q.path.support ⊆ w.path.support ∧
      q.contact = w.contact := by
  let q : Arm T n r s :=
    { w with
      path := w.path.bypass
      inside := fun v hv => w.inside v (w.path.support_bypass_subset_support hv) }
  exact ⟨q, w.path.bypass_isPath, w.path.support_bypass_subset_support, rfl⟩

end Collar

end
end FixedChart
