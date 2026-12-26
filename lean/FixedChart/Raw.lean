-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Insertion

@[expose] public section

/-! # Uncolored triangulated faces of a vertex split
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open scoped Sym2
variable {T : PeriodicTriangulation} {p : Patch T} {B : Frontier p} {A : Diagram B}

/-- An uncolored sphere over a disk. An old face is a face in the
original triangulation. New faces are indexed by link edges and by
the two common neighbors of the split vertices. -/
structure SplitTable (B : Frontier p) (E : Set (Sym2 T.V)) (O : Finset T.F) (x y : T.V) where
  S : FiniteSphericalTriangulation
  U : Finset T.V
  vertex : S.V ≃ (↥U ⊕ Bool)
  vertices : ∀ v, v ∈ U ↔ v ∈ B.D.inside ∪ B.D.boundary
  edges : ∀ a b : ↥U,
    S.G.Adj (vertex.symm (Sum.inl a)) (vertex.symm (Sum.inl b)) ↔
      T.G.Adj a.val b.val ∧ s(a.val,b.val) ∈ E
  embed : T.V → S.V
  same : ∀ z ∈ U, ∀ u : ↥U, u.val = z → embed z = vertex.symm (Sum.inl u)
  old : T.F → S.F
  strip : T.V → S.F
  join : Bool → S.F
  index : S.F → Name T
  old_id : ∀ t ∈ O, index (old t) = Sum.inl t
  strip_id : ∀ v ∈ B.D.boundary, index (strip v) = Sum.inr (Sum.inl v)
  join_id : ∀ b, index (join b) = Sum.inr (Sum.inr b)
  old_verts : ∀ t ∈ O, S.verts (old t) = embed ∘ T.triVerts t
  strip_verts : ∀ k : ℕ, S.verts (strip (B.atIndex k)) =
    ![vertex.symm (Sum.inr (if betweenCuts B x y (B.atIndex k) then false else true)),
      embed (B.atIndex (k+1)), embed (B.atIndex k)]
  left : S.verts (join true) = ![vertex.symm (Sum.inr true),vertex.symm (Sum.inr false),embed x]
  right : S.verts (join false) = ![vertex.symm (Sum.inr true),embed y,vertex.symm (Sum.inr false)]

namespace SplitTable
variable {x y : T.V} {O : Finset T.F} {E : Set (Sym2 T.V)} (J : SplitTable B E O x y)

def pos (v : J.S.V) : ℂ :=
  Sum.elim (fun u : ↥J.U => T.pos u.val) (fun _ => 0) (J.vertex v)

theorem embed_pos {z : T.V} (hz : z ∈ B.D.inside ∪ B.D.boundary) :
    J.pos (J.embed z) = T.pos z := by
  have h := (J.vertices z).mpr hz
  rw [J.same z h ⟨z,h⟩ rfl]
  simp [pos]

theorem old_inj : Set.InjOn J.old (O : Set T.F) := by
  intro a ha b hb he
  exact Sum.inl.inj ((J.old_id a ha).symm.trans ((congrArg J.index he).trans (J.old_id b hb)))

def patch (hs : p.w.support ⊆ O)
    (hv : ∀ t ∈ O, ∀ j, T.triVerts t j ∈ B.D.inside ∪ B.D.boundary) : J.S.PlanarPatch where
  Fpl := p.w.support.image J.old
  embed := J.pos
  pos_area := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
    rw [J.old_verts a (hs ha)]
    have hh : (fun j => J.pos ((J.embed ∘ T.triVerts a) j)) = T.triPos a :=
      funext fun j => J.embed_pos (hv a (hs ha) j)
    rw [hh]
    exact T.tri_pos_area a

def cap (hs : p.w.support ⊆ O)
    (hv : ∀ t ∈ O, ∀ j, T.triVerts t j ∈ B.D.inside ∪ B.D.boundary)
    (c : Bool) : Cap p where
  sphere := J.S
  retained := J.U
  vertex := J.vertex
  color := c
  patch := J.patch hs hv
  face := Equiv.ofBijective (fun t : ↥p.w.support =>
    (⟨J.old t.val, Finset.mem_image_of_mem _ t.property⟩ : ↥(p.w.support.image J.old))) (by
      constructor
      · exact fun a b he => Subtype.ext (J.old_inj (hs a.property) (hs b.property)
          (congrArg Subtype.val he))
      · rintro ⟨t,ht⟩
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
        exact ⟨⟨a,ha⟩,rfl⟩)
  same := by
    intro t j
    change ∃ u : ↥J.U, u.val = T.triVerts t.val j ∧ J.vertex (J.S.verts (J.old t.val) j) = _
    have hu := (J.vertices _).mpr (hv _ (hs t.property) j)
    refine ⟨⟨_,hu⟩, rfl, ?_⟩
    rw [J.old_verts _ (hs t.property),Function.comp_apply,J.same _ hu ⟨_,hu⟩ rfl]
    exact J.vertex.apply_symm_apply _

end SplitTable

end
end FixedChart
