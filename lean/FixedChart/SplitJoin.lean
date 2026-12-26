-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import FixedChart.Defs
public import FixedChart.Splitting

@[expose] public section

/-! # Reverse sides and dual connectivity after a vertex split
Version 1.
-/

set_option autoImplicit false

open PercolationRSW

namespace FixedChart
noncomputable section

namespace Splitting.Plan

variable {S : FiniteSphericalTriangulation} (D : Plan S)

private def liftedSide (d : S.F × Fin 3) :=
  side D.verts (.inl d.1, d.2)

private theorem lifted_pair (d : S.F × Fin 3) :
    D.liftedSide d =
      (D.lift (D.flag d.1) (side S.verts d).1,
       D.lift (D.flag d.1) (side S.verts d).2) ∧
    D.liftedSide (S.oppSpoke d) =
      (D.lift (D.flag (S.oppSpoke d).1) (side S.verts d).2,
       D.lift (D.flag (S.oppSpoke d).1) (side S.verts d).1) := by
  refine ⟨rfl, ?_⟩
  unfold liftedSide
  rw [D.old_side (S.oppSpoke d), opp (S := S) d] <;> rfl

private theorem reverse_swap {V : Type} {p q : V × V}
    (h : p = q.swap) : q = p.swap := by
  rw [h, Prod.swap_swap]

/-- Both lifted sides have their reverses in the same new triangle. -/
private def Via (d e : S.F × Fin 3) (b : Bool) (i j : Fin 3) : Prop :=
  D.liftedSide d = (side D.verts (.inr b, i)).swap ∧
  D.liftedSide e = (side D.verts (.inr b, j)).swap

private def Linked (d e : S.F × Fin 3) : Prop :=
  D.liftedSide d = (D.liftedSide e).swap ∨
    ∃ (b : Bool) (i j : Fin 3), D.Via d e b i j

/-- A dart issuing from the old apex crosses a new triangle precisely
at one of the two changes of fan. -/
private theorem outgoing (d : S.F × Fin 3)
    (ha : (side S.verts d).1 = D.a) :
    ((side S.verts d).2 = D.x ∧ D.Via d (S.oppSpoke d) true 1 0) ∨
    ((side S.verts d).2 = D.y ∧ D.Via d (S.oppSpoke d) false 0 2) ∨
    ((side S.verts d).2 ≠ D.x ∧ (side S.verts d).2 ≠ D.y ∧
      D.liftedSide d = (D.liftedSide (S.oppSpoke d)).swap) := by
  obtain ⟨hd, he⟩ := D.lifted_pair d
  rcases D.turns d ha with ⟨hx, hb, hc⟩ | ⟨hy, hb, hc⟩ | ⟨hx, hy, hbc⟩
  · simp [lift, ha, hx, hb, hc, D.ax.symm.ne] at hd he
    exact Or.inl ⟨hx, hd, he⟩
  · simp [lift, ha, hy, hb, hc, D.ay.symm.ne] at hd he
    exact Or.inr (Or.inl ⟨hy, hd, he⟩)
  · refine Or.inr (Or.inr ⟨hx, hy, ?_⟩)
    rw [hd, he, hbc] <;> rfl

private theorem link_from_apex (d : S.F × Fin 3)
    (ha : (side S.verts d).1 = D.a) :
    D.Linked d (S.oppSpoke d) := by
  rcases D.outgoing d ha with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩
  · exact Or.inr ⟨true, 1, 0, h⟩
  · exact Or.inr ⟨false, 0, 2, h⟩
  · exact Or.inl h

/-- Every old dual adjacency lifts to either one step or two steps
through a new triangle. -/
private theorem old_link (d : S.F × Fin 3) :
    D.Linked d (S.oppSpoke d) := by
  by_cases ha : (side S.verts d).1 = D.a
  · exact D.link_from_apex d ha
  by_cases hz : (side S.verts d).2 = D.a
  · have ha' : (side S.verts (S.oppSpoke d)).1 = D.a :=
      (congrArg Prod.fst (opp (S := S) d)).trans hz
    have h := D.link_from_apex (S.oppSpoke d) ha'
    rw [S.oppSpoke_invol d] at h
    rcases h with h | ⟨b, i, j, hi, hj⟩
    · exact Or.inl (reverse_swap h)
    · exact Or.inr ⟨b, j, i, hj, hi⟩
  · obtain ⟨hd, he⟩ := D.lifted_pair d
    simp only [lift, ite_eq_right ha, ite_eq_right hz] at hd he
    left
    rw [hd, he] <;> rfl

/-- The two sides at the cut vertex x. -/
private theorem true_sides :
    ∃ d : S.F × Fin 3, D.Via d (S.oppSpoke d) true 1 0 := by
  obtain ⟨t, i, ha, hx⟩ := S.edge_covered D.ax
  refine ⟨(t, i), ?_⟩
  rcases D.outgoing (t, i) ha with ⟨_, h⟩ | ⟨hy, _⟩ | ⟨hn, _⟩
  · exact h
  · exact (D.xy (hx.symm.trans hy)).elim
  · exact (hn hx).elim

/-- The two sides at the cut vertex y. -/
private theorem false_sides :
    ∃ d : S.F × Fin 3, D.Via d (S.oppSpoke d) false 0 2 := by
  obtain ⟨t, i, ha, hy⟩ := S.edge_covered D.ay
  refine ⟨(t, i), ?_⟩
  rcases D.outgoing (t, i) ha with ⟨hx, _⟩ | ⟨_, h⟩ | ⟨_, hn, _⟩
  · exact (D.xy (hx.symm.trans hy)).elim
  · exact h
  · exact (hn hy).elim

/-- Every directed side in the split table has a reverse. -/
theorem all_reverse : Complete D.verts := by
  rintro ⟨f, k⟩
  cases f with
  | inl t =>
    rcases D.old_link (t, k) with h | ⟨b, i, _, h, _⟩
    · exact ⟨(.inl (S.oppSpoke (t, k)).1, (S.oppSpoke (t, k)).2),
        reverse_swap h⟩
    · exact ⟨(.inr b, i), reverse_swap h⟩
  | inr b =>
    cases b with
    | false =>
      obtain ⟨d, hd, he⟩ := D.false_sides
      fin_cases k
      · exact ⟨(.inl d.1, d.2), hd⟩
      · exact ⟨(.inr true, 2), rfl⟩
      · exact ⟨(.inl (S.oppSpoke d).1, (S.oppSpoke d).2), he⟩
    | true =>
      obtain ⟨d, hd, he⟩ := D.true_sides
      fin_cases k
      · exact ⟨(.inl (S.oppSpoke d).1, (S.oppSpoke d).2), he⟩
      · exact ⟨(.inl d.1, d.2), hd⟩
      · exact ⟨(.inr false, 1), rfl⟩

private theorem near_symm {s t : S.F ⊕ Bool}
    (h : Near D.verts s t) : Near D.verts t s := by
  obtain ⟨i, j, hij⟩ := h
  exact ⟨j, i, reverse_swap hij⟩

private theorem path_symm {s t : S.F ⊕ Bool}
    (h : Relation.ReflTransGen (Near D.verts) s t) :
    Relation.ReflTransGen (Near D.verts) t s := by
  induction h with
  | refl => exact .refl
  | @tail u v _ huv ih =>
    have hvu : Relation.ReflTransGen (Near D.verts) v u :=
      .tail .refl (D.near_symm huv)
    exact hvu.trans ih

private theorem lifted_step (d : S.F × Fin 3) :
    Relation.ReflTransGen (Near D.verts)
      (.inl d.1) (.inl (S.oppSpoke d).1) := by
  rcases D.old_link d with h | ⟨b, i, j, hd, he⟩
  · exact .tail .refl ⟨d.2, (S.oppSpoke d).2, h⟩
  · have h₁ : Near D.verts (.inl d.1) (.inr b) :=
      ⟨d.2, i, hd⟩
    have h₂ : Near D.verts (.inl (S.oppSpoke d).1) (.inr b) :=
      ⟨(S.oppSpoke d).2, j, he⟩
    exact .tail (.tail .refl h₁) (D.near_symm h₂)

/-- Lift a path in the original dual graph. -/
private theorem old_joined (s t : S.F) :
    Relation.ReflTransGen (Near D.verts) (.inl s) (.inl t) := by
  have h := (SimpleGraph.reachable_iff_reflTransGen s t).mp
    (S.dual_connected s t)
  induction h with
  | refl => exact .refl
  | @tail u v _ hadj ih =>
    refine ih.trans ?_
    rw [SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [← hi]
      exact D.lifted_step (u, i)
    · rw [← hi]
      exact D.path_symm (D.lifted_step (v, i))

/-- Each new triangle is adjacent to a lifted old triangle. -/
private theorem attached (s : S.F ⊕ Bool) :
    ∃ t : S.F, Relation.ReflTransGen (Near D.verts) (.inl t) s := by
  cases s with
  | inl t => exact ⟨t, .refl⟩
  | inr b =>
    cases b with
    | false =>
      obtain ⟨d, hd, _⟩ := D.false_sides
      exact ⟨d.1, .tail .refl ⟨d.2, 0, hd⟩⟩
    | true =>
      obtain ⟨d, hd, _⟩ := D.true_sides
      exact ⟨d.1, .tail .refl ⟨d.2, 1, hd⟩⟩

/-- The split triangle table has connected dual adjacency. -/
theorem joined : Joined D.verts := by
  intro s t
  obtain ⟨u, hs⟩ := D.attached s
  obtain ⟨v, ht⟩ := D.attached t
  exact ((D.path_symm hs).trans (D.old_joined u v)).trans ht

end Splitting.Plan
end
end FixedChart
