-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Chain
public import FixedChart.OnWalk

@[expose] public section

/-! # Directed edge currents of a path closed through a hub

The oriented boundary of the simple cycle through the distinguished
hub in Lemma 3.2.
Version 1.
-/

set_option autoImplicit false

open PercolationRSW
open scoped Classical

namespace FixedChart
noncomputable section
namespace Chain

private def hit (P : Prop) : ℤ :=
  if P then 1 else 0

private theorem hit_false : hit False = 0 := by
  simp [hit]

private theorem hit_add {P Q : Prop} (h : P → ¬ Q) :
    hit P + hit Q = hit (P ∨ Q) := by
  by_cases hp : P
  · simp [hit, hp, h hp]
  · by_cases hq : Q <;> simp [hit, hp, hq]

private theorem hit_sub_one {P Q : Prop} (h : P → ¬ Q) :
    hit P - hit Q = 1 ↔ P := by
  by_cases hp : P
  · simp [hit, hp, h hp]
  · by_cases hq : Q <;> norm_num [hit, hp, hq]

/-- The two orientations of a tested edge contribute opposite signs. -/
private theorem edge_test_value {V : Type} (u v x y : V) :
    edge (test u v) x y =
      hit (u = x ∧ v = y) - hit (v = x ∧ u = y) := by
  have htest (i j : V) : test u v i j = hit (u = i ∧ v = j) := by
    by_cases h : i = u ∧ j = v
    · rcases h with ⟨rfl, rfl⟩
      simp [test, hit]
    · have h' : ¬ (u = i ∧ v = j) :=
        fun e => h ⟨e.1.symm, e.2.symm⟩
      simp [test, hit, h, h']
  rw [edge, htest x y, htest y x,
    show (u = y ∧ v = x) ↔ (v = x ∧ u = y) from and_comm]

/-- Count occurrences of the directed step from `u` to `v`,
including repeated occurrences on a general list. -/
private def stepCount {V : Type} (u v : V) : List V → ℤ
  | [] => 0
  | [_] => 0
  | x :: y :: L => hit (u = x ∧ v = y) + stepCount u v (y :: L)

/-- The current is the forward count minus the reverse count. -/
private theorem walk_counts {V : Type} (u v : V) (L : List V) :
    walk (test u v) L = stepCount u v L - stepCount v u L := by
  induction L with
  | nil => simp [walk, stepCount]
  | cons x L ih =>
    cases L with
    | nil => simp [walk, stepCount]
    | cons y L =>
      simp only [walk, edge_test_value, ih, stepCount]
      abel

private theorem no_step_short {V : Type} {L : List V} {u v : V}
    (hl : L.length ≤ 1) : ¬ Count.UsesStep L u v := by
  rintro ⟨s, t, h⟩
  rw [h, List.length_append, List.length_cons, List.length_cons] at hl
  omega

private theorem step_pair {V : Type} {x y u v : V} {L : List V} :
    Count.UsesStep (x :: y :: L) u v ↔
      (u = x ∧ v = y) ∨ Count.UsesStep (y :: L) u v := by
  constructor
  · rintro ⟨s, t, h⟩
    cases s with
    | nil =>
      change x :: y :: L = u :: v :: t at h
      exact Or.inl ⟨(List.cons.inj h).1.symm,
        (List.cons.inj (List.cons.inj h).2).1.symm⟩
    | cons z s =>
      exact Or.inr ⟨s, t, (List.cons.inj h).2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨s, t, h⟩)
    · exact ⟨[], L, rfl⟩
    · exact ⟨x :: s, t, congrArg (List.cons x) h⟩

/-- On a simple path each directed step occurs at most once and
its opposite cannot occur anywhere on the path. -/
private theorem stepCount_spec {V : Type} (u v : V) (L : List V)
    (hn : L.Nodup) :
    stepCount u v L = hit (Count.UsesStep L u v) ∧
      (Count.UsesStep L u v → ¬ Count.UsesStep L v u) := by
  induction L with
  | nil =>
    have h : ¬ Count.UsesStep ([] : List V) u v :=
      no_step_short (by simp)
    simp [stepCount, h, hit_false]
  | cons x L ih =>
    cases L with
    | nil =>
      have h : ¬ Count.UsesStep [x] u v :=
        no_step_short (by simp)
      simp [stepCount, h, hit_false]
    | cons y L =>
      obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
      obtain ⟨hc, hd⟩ := ih ht
      constructor
      · rw [stepCount, hc, step_pair]
        apply hit_add
        intro h hs
        exact hx (h.1 ▸ (step_mem hs).1)
      · simp only [step_pair]
        rintro (h | h) (k | k)
        · exact hx (List.mem_cons.mpr (Or.inl (h.1.symm.trans k.2)))
        · exact hx (h.1 ▸ (step_mem k).2)
        · exact hx (k.1 ▸ (step_mem h).2)
        · exact hd h k

/-- Closing a simple path through a fresh hub gives current one
precisely on its directed edges, including the two hub edges. -/
theorem closed_walk_one {V : Type} (H a b : V) (L : List V)
    (hn : L.Nodup) (ha : L.head? = some a) (hb : L.getLast? = some b)
    (he : a ≠ b) (hH : H ∉ L) (u v : V) :
    walk (test u v) L + edge (test u v) H a + edge (test u v) b H = 1 ↔
      (u = H ∧ v = a) ∨ (u = b ∧ v = H) ∨ Count.UsesStep L u v := by
  have hHa : H ≠ a := by
    intro h
    apply hH
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp ha
    simp [ht, h]
  have hHb : H ≠ b := by
    intro h
    apply hH
    rw [h]
    exact List.mem_of_getLast? hb
  have hfrom (x : V) : ¬ Count.UsesStep L H x :=
    fun h => hH (step_mem h).1
  have hto (x : V) : ¬ Count.UsesStep L x H :=
    fun h => hH (step_mem h).2
  obtain ⟨huv, hrev⟩ := stepCount_spec u v L hn
  have hvu := (stepCount_spec v u L hn).1
  rw [walk_counts, huv, hvu, edge_test_value, edge_test_value]
  by_cases hu : u = H
  · subst u
    have hd : v = a → ¬ v = b :=
      fun h k => he (h.symm.trans k)
    simpa [hfrom, hto, hHa, hHb, hit_false, sub_eq_add_neg] using
      hit_sub_one hd
  by_cases hv : v = H
  · subst v
    have hd : u = b → ¬ u = a :=
      fun h k => he (k.symm.trans h)
    simpa [hfrom, hto, hHa, hHb, hit_false, sub_eq_add_neg, add_comm] using
      hit_sub_one hd
  simpa [hu, hv, hit_false] using hit_sub_one hrev

/-- Evaluating the current on a mapped list pulls the edge test
back along the vertex map. -/
private theorem walk_mapped_list {V W : Type} (f : W → W → ℤ)
    (φ : V → W) (L : List V) :
    walk f (L.map φ) = walk (fun x y => f (φ x) (φ y)) L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases L with
    | nil => rfl
    | cons y L =>
      rw [List.map_cons] at ih
      simp only [List.map_cons, walk, edge, ih]

private theorem mapped_support_ends {V W : Type} {G : SimpleGraph V}
    {a b : V} (w : G.Walk a b) (φ : V → W) :
    (w.support.map φ).head? = some (φ a) ∧
      (w.support.map φ).getLast? = some (φ b) := by
  induction w with
  | nil => exact ⟨rfl, rfl⟩
  | @cons a z b e t ih =>
    refine ⟨rfl, ?_⟩
    have ht : t.support = z :: t.support.tail := by
      cases t <;> rfl
    have hl := ih.2
    rw [ht, List.map_cons] at hl
    rw [SimpleGraph.Walk.support_cons, ht, List.map_cons, List.map_cons,
      List.getLast?_cons_cons]
    exact hl

/-- The cap map preserves simplicity on every retained vertex list. -/
private theorem nodup_up {T : PeriodicTriangulation} {p : Patch T}
    (C : Cap p) (L : List T.V) (hn : L.Nodup)
    (hr : ∀ x ∈ L, x ∈ C.retained) :
    (L.map C.up).Nodup := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
    have hr' : ∀ y ∈ L, y ∈ C.retained :=
      fun y hy => hr y (List.mem_cons_of_mem x hy)
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ht hr'⟩
    intro h
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp h
    have hyx : y = x := C.up_inj (hr' y hy) (hr x (by simp)) heq
    exact hx (hyx ▸ hy)

/-- The current of a retained piece closed through the distinguished
hub detects exactly the prescribed oriented hub boundary. -/
theorem hub_boundary_one {T : PeriodicTriangulation} {p : Patch T}
    {B : Frontier p} {P : List T.V} {g : Excursion B.D P} (C : Cap p)
    (hr : ∀ x ∈ g.w.support, x ∈ C.retained) (u v : C.sphere.V) :
    walk (fun x y => test u v (C.up x) (C.up y)) g.w.support +
      edge (test u v) (C.hub true) (C.up g.a) +
      edge (test u v) (C.up g.b) (C.hub true) = 1 ↔ hubBoundary C g u v := by
  have hn := nodup_up C g.w.support g.path.support_nodup hr
  obtain ⟨ha, hb⟩ := mapped_support_ends g.w C.up
  have he : C.up g.a ≠ C.up g.b := by
    intro h
    exact g.different (C.up_inj (hr g.a g.w.start_mem_support)
      (hr g.b g.w.end_mem_support) h)
  have hH : C.hub true ∉ g.w.support.map C.up := by
    intro h
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp h
    exact C.up_ne (hr x hx) true heq
  simpa only [walk_mapped_list, mapped_step, hubBoundary] using
    closed_walk_one (C.hub true) (C.up g.a) (C.up g.b)
      (g.w.support.map C.up) hn ha hb he hH u v

end Chain
end
end FixedChart
