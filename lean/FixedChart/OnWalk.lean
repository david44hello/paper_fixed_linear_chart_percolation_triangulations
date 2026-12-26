-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Separation
public import FixedChart.SplitPath

@[expose] public section

/-! # Projection of walks and paths along their used edges

Transport paths avoiding the two fan vertices while preserving their
vertex lists and directed steps.
Version 1.
-/

set_option autoImplicit false

open SimpleGraph

namespace FixedChart
noncomputable section

/-- A walk can be projected whenever the vertex map preserves adjacency
on each directed step of its support. -/
theorem project_walk {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W}
    {a b : V} (w : G.Walk a b) (f : V → W)
    (hadj : ∀ u v, Count.UsesStep w.support u v → J.Adj (f u) (f v)) :
    ∃ p : J.Walk (f a) (f b), p.support = w.support.map f := by
  revert hadj
  induction w with
  | nil =>
    intro _
    exact ⟨Walk.nil, rfl⟩
  | @cons a z b e t ih =>
    intro hadj
    have he : J.Adj (f a) (f z) :=
      hadj a z ((usesStep_cons_iff e t).mpr (Or.inl ⟨rfl, rfl⟩))
    have ht : ∀ u v, Count.UsesStep t.support u v → J.Adj (f u) (f v) := by
      intro u v h
      exact hadj u v ((usesStep_cons_iff e t).mpr (Or.inr h))
    obtain ⟨p, hp⟩ := ih ht
    refine ⟨Walk.cons he p, ?_⟩
    simp only [Walk.support_cons, List.map_cons, hp]

/-- Injectivity on the entries of a list suffices to preserve
the absence of repetitions. -/
private theorem nodup_projected_list {V W : Type} (L : List V) (f : V → W)
    (hn : L.Nodup) (hinj : Set.InjOn f {v | v ∈ L}) :
    (L.map f).Nodup := by
  revert hn hinj
  induction L with
  | nil =>
    intro _ _
    simp
  | cons a L ih =>
    intro hn hinj
    obtain ⟨ha, hL⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨v, hv, he⟩ := List.mem_map.mp h
      have hva : v = a :=
        hinj (List.mem_cons_of_mem a hv) (List.mem_cons.mpr (Or.inl rfl)) he
      exact ha (hva ▸ hv)
    · apply ih hL
      intro x hx y hy hxy
      exact hinj (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem a hy) hxy

/-- A projected simple path remains simple when the vertex map is
injective on the vertices visited by the original path. -/
theorem project_path {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W}
    {a b : V} (w : G.Walk a b) (f : V → W)
    (hadj : ∀ u v, Count.UsesStep w.support u v → J.Adj (f u) (f v))
    (hp : w.IsPath) (hinj : Set.InjOn f {v | v ∈ w.support}) :
    ∃ p : J.Walk (f a) (f b), p.support = w.support.map f ∧ p.IsPath := by
  obtain ⟨p, he⟩ := project_walk w f hadj
  refine ⟨p, he, ?_⟩
  rw [Walk.isPath_def, he]
  exact nodup_projected_list w.support f hp.support_nodup hinj

/-- The directed steps of a mapped list are exactly the images of
the directed steps of the original list. -/
theorem mapped_step {V W : Type} (L : List V) (f : V → W) (x y : W) :
    Count.UsesStep (L.map f) x y ↔
      ∃ u v, Count.UsesStep L u v ∧ f u = x ∧ f v = y := by
  constructor
  · rintro ⟨l, r, h⟩
    induction l generalizing L with
    | nil =>
      cases L with
      | nil => simp at h
      | cons u L =>
        cases L with
        | nil => simp at h
        | cons v L =>
          change f u :: f v :: L.map f = x :: y :: r at h
          exact ⟨u, v, ⟨[], L, rfl⟩, (List.cons.inj h).1,
            (List.cons.inj (List.cons.inj h).2).1⟩
    | cons z l ih =>
      cases L with
      | nil => simp at h
      | cons a L =>
        change f a :: L.map f = z :: (l ++ (x :: y :: r)) at h
        obtain ⟨u, v, ⟨s, t, hs⟩, hu, hv⟩ := ih L (List.cons.inj h).2
        exact ⟨u, v, ⟨a :: s, t, congrArg (List.cons a) hs⟩, hu, hv⟩
  · rintro ⟨u, v, ⟨l, r, rfl⟩, rfl, rfl⟩
    refine ⟨l.map f, r.map f, ?_⟩
    simp only [List.map_append, List.map_cons]

end
end FixedChart
