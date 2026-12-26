-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Block

@[expose] public section

/-! # Containment of a block face on the right of a cycle

Dual connectivity and boundary edges for the two-fan construction
in Lemma 3.2.
Version 1.
-/

set_option autoImplicit false

open PercolationRSW SimpleGraph

namespace FixedChart
noncomputable section
namespace Block

/-- Both endpoints of a directed cycle step belong to the cycle. -/
private theorem cycle_step_points {V : Type} {G : SimpleGraph V}
    {h x y : V} (Q : Cycle G h) (hs : Q.step x y) :
    x ∈ Q.points ∧ y ∈ Q.points := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hp
  · exact ⟨Or.inl rfl, Or.inr Q.path.start_mem_support⟩
  · exact ⟨Or.inr Q.path.end_mem_support, Or.inl rfl⟩
  · obtain ⟨hx, hy⟩ := step_mem hp
    exact ⟨Or.inr hx, Or.inr hy⟩

/-- A dual route cannot leave the right side of a cycle whose
vertices all belong to the deleted primal graph. -/
theorem face_subset_of_cycle (S : FiniteSphericalTriangulation)
    {K : Set S.V} {h : S.V} (Q : Cycle S.G h) (U : Set S.F)
    (hq : ∀ u v, Q.step u v ↔ boundary S U u v)
    (hK : Q.points ⊆ K) {t : S.F} (ht : t ∈ U) :
    face S K t ⊆ U := by
  have stay {f g : S.F} (hf : f ∈ U) (he : route S K f g) : g ∈ U := by
    obtain ⟨j, rfl, hfree⟩ := he
    by_contra hout
    have hb : boundary S U (S.verts f (j + 2)) (S.verts f (j + 1)) :=
      ⟨f, j, ⟨rfl, rfl⟩, hf, hout⟩
    obtain ⟨hx, hy⟩ := cycle_step_points Q ((hq _ _).mpr hb)
    exact hfree ⟨hK hx, hK hy⟩
  intro f hf
  change Relation.ReflTransGen (route S K) t f at hf
  induction hf with
  | refl => exact ht
  | tail _ he ih => exact stay ih he

/-- The face extends across any edge with an endpoint outside `K`. -/
theorem face_across (S : FiniteSphericalTriangulation)
    {K : Set S.V} {t f : S.F} (j : Fin 3)
    (hf : f ∈ face S K t)
    (h : S.verts f (j + 2) ∉ K ∨ S.verts f (j + 1) ∉ K) :
    (S.oppSpoke (f, j)).1 ∈ face S K t := by
  change Relation.ReflTransGen (route S K) t f at hf
  change Relation.ReflTransGen (route S K) t (S.oppSpoke (f, j)).1
  refine hf.tail ⟨j, rfl, ?_⟩
  rintro ⟨hx, hy⟩
  exact h.elim (fun hn => hn hx) (fun hn => hn hy)

/-- Every boundary edge of a face has both endpoints in `K`. -/
theorem face_internal_edge (S : FiniteSphericalTriangulation)
    {K : Set S.V} {x y : S.V} {t : S.F}
    (h : boundary S (face S K t) x y) :
    x ∈ K ∧ y ∈ K := by
  obtain ⟨f, j, ⟨rfl, rfl⟩, hf, hout⟩ := h
  constructor
  · by_contra hx
    exact hout (face_across S j hf (Or.inl hx))
  · by_contra hy
    exact hout (face_across S j hf (Or.inr hy))

/-- The triangle on the right of a directed face boundary edge
belongs to the right side of the containing cycle. -/
theorem face_boundary_right (S : FiniteSphericalTriangulation)
    {K : Set S.V} {h : S.V} (Q : Cycle S.G h) (U : Set S.F)
    (hq : ∀ u v, Q.step u v ↔ boundary S U u v)
    (hK : Q.points ⊆ K) {t : S.F} (ht : t ∈ U)
    {x y : S.V} (hb : boundary S (face S K t) x y) :
    ∃ f ∈ U, ∃ j : Fin 3, side S x y f j := by
  obtain ⟨f, j, hs, hf, _⟩ := hb
  exact ⟨f, face_subset_of_cycle S Q U hq hK ht hf, j, hs⟩

/-- Each directed face boundary edge lies in the closed right side
of the cycle. It follows the cycle or has both triangles in `U`. -/
theorem face_boundary_closed (S : FiniteSphericalTriangulation)
    {K : Set S.V} {h : S.V} (Q : Cycle S.G h) (U : Set S.F)
    (hq : ∀ u v, Q.step u v ↔ boundary S U u v)
    (hK : Q.points ⊆ K) {t : S.F} (ht : t ∈ U)
    {x y : S.V} (hb : boundary S (face S K t) x y) :
    Q.step x y ∨ openEdge S U x y := by
  obtain ⟨f, hf, j, hs⟩ := face_boundary_right S Q U hq hK ht hb
  by_cases hg : (S.oppSpoke (f, j)).1 ∈ U
  · exact Or.inr ⟨f, j, hs, hf, hg⟩
  · exact Or.inl ((hq x y).mpr ⟨f, j, hs, hf, hg⟩)

/-- Reversing an open edge exchanges its two incident triangles. -/
theorem openEdge_symm (S : FiniteSphericalTriangulation)
    {F : Set S.F} {x y : S.V} (h : openEdge S F x y) :
    openEdge S F y x := by
  obtain ⟨f, j, ⟨hx, hy⟩, hf, hg⟩ := h
  refine ⟨(S.oppSpoke (f, j)).1, (S.oppSpoke (f, j)).2,
    ⟨(S.oppSpoke_verts_2 f j).trans hy,
      (S.oppSpoke_verts_1 f j).trans hx⟩, hg, ?_⟩
  change (S.oppSpoke (S.oppSpoke (f, j))).1 ∈ F
  rw [S.oppSpoke_invol]
  exact hf

theorem openEdge_swap (S : FiniteSphericalTriangulation)
    {F : Set S.F} {x y : S.V} :
    openEdge S F x y ↔ openEdge S F y x :=
  ⟨openEdge_symm S, openEdge_symm S⟩

end Block
end
end FixedChart
