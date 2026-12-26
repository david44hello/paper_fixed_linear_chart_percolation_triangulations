-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Frontier

@[expose] public section

/-! # First contact with a crosscut along retained edges

The connecting walk in the block with the fan vertex removed,
as used in Lemma 3.2.
Version 1.
-/

set_option autoImplicit false

open PercolationRSW SimpleGraph

namespace FixedChart
noncomputable section

private theorem no_step_singleton {V : Type*} {a u v : V}
    (h : Count.UsesStep [a] u v) : False := by
  obtain ⟨l, r, he⟩ := h
  have hlen := congrArg List.length he
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  omega

variable {T : PeriodicTriangulation} {p : Patch T} {D : FixedChart.Disk p}
  {P : List T.V} {g : Excursion D P} {η : T.V → Bool} {c : Bool}

/-- Map a walk into the primal graph, preserving its vertex list
and certifying that every mapped step uses a retained edge. -/
theorem exists_mapped_walk {V : Type*} {G : SimpleGraph V}
    (Y : Set (Sym2 T.V)) (f : V → T.V)
    (hmap : ∀ u v, G.Adj u v →
      T.G.Adj (f u) (f v) ∧ s(f u, f v) ∈ Y)
    {a b : V} (q : G.Walk a b) :
    ∃ w : T.G.Walk (f a) (f b), w.support = q.support.map f ∧
      ∀ u v, Count.UsesStep w.support u v → s(u, v) ∈ Y := by
  induction q with
  | nil =>
    refine ⟨Walk.nil, rfl, ?_⟩
    intro u v h
    exact (no_step_singleton h).elim
  | @cons a x b e q ih =>
    obtain ⟨w, hw, hstep⟩ := ih
    obtain ⟨e', he⟩ := hmap a x e
    refine ⟨Walk.cons e' w, ?_, ?_⟩
    · simp only [Walk.support_cons, List.map_cons, hw]
    · intro u v h
      rcases (usesStep_cons_iff e' w).mp h with ⟨hu, hv⟩ | ht
      · rw [← hu, ← hv]
        exact he
      · exact hstep u v ht

/-- A starting vertex on the piece gives the trivial connection. -/
theorem ConnectedToPiece.of_mem (R : RightSide g) {a : T.V}
    (ha : a ∈ g.w.support) (hc : η a = c) :
    ConnectedToPiece R η c a := by
  refine ⟨a, Walk.nil, ⟨?_, ?_, ?_⟩, ha, ?_⟩
  · intro t j h
    rcases h with h | h <;> exact (no_step_singleton h).elim
  · intro t ht
    rw [Walk.support_nil, List.mem_singleton] at ht
    subst t
    exact g.contained ha
  · intro t ht
    rw [Walk.support_nil, List.mem_singleton] at ht
    subst t
    exact hc
  · intro t ht _
    simpa only [Walk.support_nil, List.mem_singleton] using ht

/-- Prepend a monochromatic edge on the closed right side.
Its initial vertex is off the piece, so the first contact is unchanged. -/
theorem ConnectedToPiece.cons {R : RightSide g} {a x : T.V}
    (h : ConnectedToPiece R η c x) (e : T.G.Adj a x)
    (hs : sideEdge T R.cells a x)
    (hd : a ∈ D.inside ∪ D.boundary) (hc : η a = c)
    (hmiss : a ∉ g.w.support) :
    ConnectedToPiece R η c a := by
  obtain ⟨z, w, hw, hz, hfirst⟩ := h
  refine ⟨z, Walk.cons e w, ⟨?_, ?_, ?_⟩, hz, ?_⟩
  · intro t j ht
    unfold traversed at ht
    rw [usesStep_cons_iff, usesStep_cons_iff] at ht
    rcases ht with (⟨hu, hv⟩ | h) | (⟨hu, hv⟩ | h)
    · exact hs t j (Or.inl ⟨hu.symm, hv.symm⟩)
    · exact hw.side t j (Or.inl h)
    · exact hs t j (Or.inr ⟨hv.symm, hu.symm⟩)
    · exact hw.side t j (Or.inr h)
  · intro t ht
    rw [Walk.support_cons, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact hd
    · exact hw.body t ht
  · intro t ht
    rw [Walk.support_cons, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact hc
    · exact hw.color t ht
  · intro t ht hg
    rw [Walk.support_cons, List.mem_cons] at ht
    exact hfirst t (ht.resolve_left (fun he => hmiss (he ▸ hg))) hg

variable (R : RightSide g) (U : Set T.V) (Y : Set (Sym2 T.V))
  (hsep : ∀ u ∈ U, u ∉ g.w.support → ∀ v, T.G.Adj u v →
    s(u, v) ∈ Y → v ∈ U ∧ sideEdge T R.cells u v)
  (hD : U ⊆ D.inside ∪ D.boundary)

include hsep hD

/-- Stop a monochromatic walk at its first contact with the piece.
Before that contact, the incidence hypothesis keeps each successive
vertex in `U` and each traversed edge on the closed right side. -/
theorem connection_of_walk {a b : T.V} (q : T.G.Walk a b)
    (hcol : ∀ t ∈ q.support, η t = c)
    (ha : a ∈ U) (hb : b ∈ g.w.support)
    (hstep : ∀ u v, Count.UsesStep q.support u v → s(u, v) ∈ Y) :
    ConnectedToPiece R η c a := by
  revert hcol ha hb hstep
  induction q with
  | @nil a =>
    intro hcol _ hb _
    exact ConnectedToPiece.of_mem R hb (hcol a (by simp))
  | @cons a x b e q ih =>
    intro hcol ha hb hstep
    have hca : η a = c := hcol a (Walk.start_mem_support (Walk.cons e q))
    by_cases hhit : a ∈ g.w.support
    · exact ConnectedToPiece.of_mem R hhit hca
    have he : s(a, x) ∈ Y :=
      hstep a x ((usesStep_cons_iff e q).mpr (Or.inl ⟨rfl, rfl⟩))
    obtain ⟨hx, hs⟩ := hsep a ha hhit x e he
    have htail : ConnectedToPiece R η c x := by
      refine ih ?_ hx hb ?_
      · intro t ht
        exact hcol t (List.mem_cons_of_mem a ht)
      · intro u v huv
        exact hstep u v ((usesStep_cons_iff e q).mpr (Or.inr huv))
    exact htail.cons e hs (hD ha) hca hhit

variable {V : Type*} {G : SimpleGraph V} (f : V → T.V)
  (hmap : ∀ u v, G.Adj u v →
    T.G.Adj (f u) (f v) ∧ s(f u, f v) ∈ Y)

include hmap

/-- A walk in the graph remaining after removal of the fan vertex
gives a connection whenever its mapped vertices have the required
color and its mapped endpoints lie in `U` and on the piece. -/
theorem connection_of_mapped_walk {a b : V} (q : G.Walk a b)
    (hcol : ∀ t ∈ q.support, η (f t) = c)
    (ha : f a ∈ U) (hb : f b ∈ g.w.support) :
    ConnectedToPiece R η c (f a) := by
  obtain ⟨w, hw, hstep⟩ := exists_mapped_walk (T := T) Y f hmap q
  refine connection_of_walk R U Y hsep hD w ?_ ha hb hstep
  intro t ht
  rw [hw] at ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  exact hcol u hu

/-- Reachability suffices when the whole source graph is monochromatic.
In particular, this applies to the connected graph `K - H`. -/
theorem connection_of_mapped_reachable {a b : V} (hr : G.Reachable a b)
    (hcol : ∀ t, η (f t) = c)
    (ha : f a ∈ U) (hb : f b ∈ g.w.support) :
    ConnectedToPiece R η c (f a) := by
  obtain ⟨q⟩ := hr
  exact connection_of_mapped_walk R U Y hsep hD f hmap q
    (fun t _ => hcol t) ha hb

end
end FixedChart
