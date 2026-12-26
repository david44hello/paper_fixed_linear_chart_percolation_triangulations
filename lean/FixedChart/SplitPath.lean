-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.CutUnique

@[expose] public section

/-! # Splitting and joining simple paths for the landing argument

Combinatorial walk lemmas for Lemma 3.2.
Version 1.
-/

set_option autoImplicit false

open SimpleGraph

namespace FixedChart
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {a b z u v : V}

private theorem support_start_cons (q : G.Walk a b) :
    q.support = a :: q.support.tail := by
  cases q <;> rfl

/-! ## Joining paths at a common endpoint -/

/-- A concatenation is a path exactly when both walks are paths and
their only common vertex is the joining vertex. -/
theorem isPath_append_iff (p : G.Walk a z) (r : G.Walk z b) :
    (p.append r).IsPath ↔
      p.IsPath ∧ r.IsPath ∧
      ∀ x ∈ p.support, x ∈ r.support → x = z := by
  have hr := support_start_cons r
  constructor
  · intro h
    have hn := h.support_nodup
    rw [Walk.support_append, List.nodup_append] at hn
    obtain ⟨hp, ht, hd⟩ := hn
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isPath_def]
      exact hp
    · rw [Walk.isPath_def, hr, List.nodup_cons]
      exact ⟨fun hz => hd z p.end_mem_support z hz rfl, ht⟩
    · intro x hx hx'
      rw [hr, List.mem_cons] at hx'
      exact hx'.resolve_right (fun hxt => hd x hx x hxt rfl)
  · rintro ⟨hp, hpath, hmeet⟩
    have hn := hpath.support_nodup
    rw [hr, List.nodup_cons] at hn
    rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
    refine ⟨hp.support_nodup, hn.2, ?_⟩
    intro x hx y hy hxy
    subst y
    have hxz : x = z := by
      apply hmeet x hx
      rw [hr, List.mem_cons]
      exact Or.inr hy
    rw [hxz] at hy
    exact hn.1 hy

/-- Join two paths whose supports meet only at the joining vertex. -/
theorem isPath_append {p : G.Walk a z} {r : G.Walk z b}
    (hp : p.IsPath) (hr : r.IsPath)
    (hmeet : ∀ x ∈ p.support, x ∈ r.support → x = z) :
    (p.append r).IsPath :=
  (isPath_append_iff p r).mpr ⟨hp, hr, hmeet⟩

/-- Follow one path to the landing vertex and the other backwards
from that vertex. This includes a trivial path on either side. -/
theorem isPath_append_reverse {p : G.Walk a z} {r : G.Walk b z}
    (hp : p.IsPath) (hr : r.IsPath)
    (hmeet : ∀ x ∈ p.support, x ∈ r.support → x = z) :
    (p.append r.reverse).IsPath := by
  apply isPath_append hp hr.reverse
  intro x hx hx'
  rw [Walk.support_reverse, List.mem_reverse] at hx'
  exact hmeet x hx hx'

/-! ## Directed steps under concatenation and reversal -/

/-- Prepending an edge adds precisely its directed step. -/
theorem usesStep_cons_iff (e : G.Adj a z) (r : G.Walk z b) :
    Count.UsesStep (Walk.cons e r).support u v ↔
      (a = u ∧ z = v) ∨ Count.UsesStep r.support u v := by
  rw [Walk.support_cons, support_start_cons r]
  constructor
  · rintro ⟨l, t, h⟩
    cases l with
    | nil =>
      change a :: z :: r.support.tail = u :: v :: t at h
      exact Or.inl ⟨(List.cons.inj h).1,
        (List.cons.inj (List.cons.inj h).2).1⟩
    | cons x l =>
      exact Or.inr ⟨l, t, (List.cons.inj h).2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨l, t, h⟩)
    · exact ⟨[], r.support.tail, rfl⟩
    · exact ⟨a :: l, t, congrArg (List.cons a) h⟩

/-- Every directed step of a concatenation occurs in one of the two
walks, with its original direction. No simplicity hypothesis is needed. -/
theorem usesStep_append_iff (p : G.Walk a z) (r : G.Walk z b) :
    Count.UsesStep (p.append r).support u v ↔
      Count.UsesStep p.support u v ∨ Count.UsesStep r.support u v := by
  revert r
  induction p with
  | nil =>
    intro r
    constructor
    · intro h
      exact Or.inr h
    · rintro (⟨l, t, h⟩ | h)
      · have hlen := congrArg List.length h
        simp only [Walk.support_nil, List.length_append, List.length_cons,
          List.length_nil] at hlen
        omega
      · exact h
  | cons e p ih =>
    intro r
    change Count.UsesStep (Walk.cons e (p.append r)).support u v ↔
      Count.UsesStep (Walk.cons e p).support u v ∨
        Count.UsesStep r.support u v
    rw [usesStep_cons_iff e (p.append r), usesStep_cons_iff e p,
      ih r, or_assoc]

/-- Reversing a walk reverses every directed step. -/
theorem usesStep_reverse_iff (q : G.Walk a b) :
    Count.UsesStep q.reverse.support u v ↔
      Count.UsesStep q.support v u := by
  have rev {L : List V} {x y : V} (h : Count.UsesStep L x y) :
      Count.UsesStep L.reverse y x := by
    obtain ⟨l, t, rfl⟩ := h
    exact ⟨t.reverse, l.reverse, by simp [List.append_assoc]⟩
  rw [Walk.support_reverse]
  constructor
  · intro h
    simpa only [List.reverse_reverse] using rev h
  · intro h
    exact rev h

/-- When two walks end at the same vertex, traversing the second
backwards reverses the direction of exactly its contribution. -/
theorem usesStep_append_reverse_iff (p : G.Walk a z) (r : G.Walk b z) :
    Count.UsesStep (p.append r.reverse).support u v ↔
      Count.UsesStep p.support u v ∨ Count.UsesStep r.support v u := by
  rw [usesStep_append_iff, usesStep_reverse_iff]

/-- A constraint on directed steps is preserved by concatenation. -/
theorem steps_append (p : G.Walk a z) (r : G.Walk z b)
    {R : V → V → Prop}
    (hp : ∀ x y, Count.UsesStep p.support x y → R x y)
    (hr : ∀ x y, Count.UsesStep r.support x y → R x y) :
    ∀ x y, Count.UsesStep (p.append r).support x y → R x y := by
  intro x y h
  rcases (usesStep_append_iff p r).mp h with h | h
  · exact hp x y h
  · exact hr x y h

/-! ## Splitting at a visited vertex -/

section Split

variable [DecidableEq V] {q : G.Walk a b}

/-- The prefix and suffix together contain every visited vertex. -/
theorem mem_support_iff_takeUntil_or_dropUntil (q : G.Walk a b)
    (hz : z ∈ q.support) :
    u ∈ q.support ↔
      u ∈ (q.takeUntil z hz).support ∨
      u ∈ (q.dropUntil z hz).support := by
  rw [← Walk.mem_support_append_iff, q.take_spec hz]

/-- Splitting at a vertex preserves all directed steps, including
the incoming and outgoing steps at the split. -/
theorem usesStep_iff_takeUntil_or_dropUntil (q : G.Walk a b)
    (hz : z ∈ q.support) :
    Count.UsesStep q.support u v ↔
      Count.UsesStep (q.takeUntil z hz).support u v ∨
      Count.UsesStep (q.dropUntil z hz).support u v := by
  rw [← usesStep_append_iff, q.take_spec hz]

theorem usesStep_of_takeUntil (hz : z ∈ q.support)
    (h : Count.UsesStep (q.takeUntil z hz).support u v) :
    Count.UsesStep q.support u v :=
  (usesStep_iff_takeUntil_or_dropUntil q hz).mpr (Or.inl h)

theorem usesStep_of_dropUntil (hz : z ∈ q.support)
    (h : Count.UsesStep (q.dropUntil z hz).support u v) :
    Count.UsesStep q.support u v :=
  (usesStep_iff_takeUntil_or_dropUntil q hz).mpr (Or.inr h)

/-- Both parts of a simple path are simple and meet only at the split. -/
theorem isPath_takeUntil_dropUntil (hq : q.IsPath) (hz : z ∈ q.support) :
    (q.takeUntil z hz).IsPath ∧ (q.dropUntil z hz).IsPath ∧
      ∀ x ∈ (q.takeUntil z hz).support,
        x ∈ (q.dropUntil z hz).support → x = z := by
  apply (isPath_append_iff (q.takeUntil z hz) (q.dropUntil z hz)).mp
  rw [q.take_spec hz]
  exact hq

/-- A vertex visited on both sides of a split is the split vertex. -/
theorem eq_of_mem_takeUntil_dropUntil (hq : q.IsPath) (hz : z ∈ q.support)
    (hu : u ∈ (q.takeUntil z hz).support)
    (hu' : u ∈ (q.dropUntil z hz).support) :
    u = z :=
  (isPath_takeUntil_dropUntil hq hz).2.2 u hu hu'

/-- The intersection of the two vertex supports is exactly `{z}`. -/
theorem support_takeUntil_inter_support_dropUntil
    (hq : q.IsPath) (hz : z ∈ q.support) :
    {x | x ∈ (q.takeUntil z hz).support} ∩
      {x | x ∈ (q.dropUntil z hz).support} = ({z} : Set V) := by
  ext x
  change (x ∈ (q.takeUntil z hz).support ∧
    x ∈ (q.dropUntil z hz).support) ↔ x = z
  constructor
  · rintro ⟨hx, hx'⟩
    exact eq_of_mem_takeUntil_dropUntil hq hz hx hx'
  · rintro rfl
    exact ⟨Walk.end_mem_support _, Walk.start_mem_support _⟩

/-- The two arms from the original endpoints to `z` are simple,
stay in the original support and share only their final vertex. -/
theorem split_path (hq : q.IsPath) (hz : z ∈ q.support) :
    (q.takeUntil z hz).IsPath ∧
    (q.dropUntil z hz).reverse.IsPath ∧
    (q.takeUntil z hz).support ⊆ q.support ∧
    (q.dropUntil z hz).reverse.support ⊆ q.support ∧
    ∀ x ∈ (q.takeUntil z hz).support,
      x ∈ (q.dropUntil z hz).reverse.support → x = z := by
  obtain ⟨hp, hr, hmeet⟩ := isPath_takeUntil_dropUntil hq hz
  refine ⟨hp, hr.reverse, ?_, ?_, ?_⟩
  · intro x hx
    exact (mem_support_iff_takeUntil_or_dropUntil q hz).mpr (Or.inl hx)
  · intro x hx
    rw [Walk.support_reverse, List.mem_reverse] at hx
    exact (mem_support_iff_takeUntil_or_dropUntil q hz).mpr (Or.inr hx)
  · intro x hx hx'
    rw [Walk.support_reverse, List.mem_reverse] at hx'
    exact hmeet x hx hx'

/-- The two arms cover the original support. -/
theorem mem_support_split_iff (q : G.Walk a b) (hz : z ∈ q.support) :
    u ∈ q.support ↔
      u ∈ (q.takeUntil z hz).support ∨
      u ∈ (q.dropUntil z hz).reverse.support := by
  rw [Walk.support_reverse, List.mem_reverse]
  exact mem_support_iff_takeUntil_or_dropUntil q hz

/-- Recover the original directed steps from the two inward arms.
The arm starting at `b` is traversed in the opposite direction. -/
theorem usesStep_split_iff (q : G.Walk a b) (hz : z ∈ q.support) :
    Count.UsesStep q.support u v ↔
      Count.UsesStep (q.takeUntil z hz).support u v ∨
      Count.UsesStep (q.dropUntil z hz).reverse.support v u := by
  rw [usesStep_reverse_iff]
  exact usesStep_iff_takeUntil_or_dropUntil q hz

/-- Removing the common endpoint from both arms leaves disjoint
vertex sets, as needed when trimming the arms before reaching `z`. -/
theorem split_path_disjoint (hq : q.IsPath) (hz : z ∈ q.support) :
    Disjoint {x | x ∈ (q.takeUntil z hz).support ∧ x ≠ z}
      {x | x ∈ (q.dropUntil z hz).reverse.support ∧ x ≠ z} := by
  obtain ⟨_, _, _, _, hmeet⟩ := split_path hq hz
  apply Set.disjoint_left.mpr
  intro x hx hx'
  exact hx.2 (hmeet x hx.1 hx'.1)

end Split

/-- Existential form of the two-arm decomposition, with no decidable
equality instance required from the caller. -/
theorem exists_split_path {q : G.Walk a b}
    (hq : q.IsPath) (hz : z ∈ q.support) :
    ∃ (p : G.Walk a z) (r : G.Walk b z),
      p.IsPath ∧ r.IsPath ∧
      p.support ⊆ q.support ∧ r.support ⊆ q.support ∧
      (∀ x ∈ p.support, x ∈ r.support → x = z) ∧
      (∀ x, x ∈ q.support ↔ x ∈ p.support ∨ x ∈ r.support) ∧
      (∀ x y, Count.UsesStep q.support x y ↔
        Count.UsesStep p.support x y ∨ Count.UsesStep r.support y x) := by
  classical
  obtain ⟨hp, hr, hps, hrs, hmeet⟩ := split_path hq hz
  refine ⟨q.takeUntil z hz, (q.dropUntil z hz).reverse,
    hp, hr, hps, hrs, hmeet, ?_, ?_⟩
  · intro x
    exact mem_support_split_iff q hz
  · intro x y
    exact usesStep_split_iff q hz

end
end FixedChart
