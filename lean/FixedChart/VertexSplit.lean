-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.LinkPlan
public import FixedChart.SplitSphere

@[expose] public section

/-! # The split face table from the single exterior cone
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Cone
open Splitting
variable {T : PeriodicTriangulation} {p : Patch T} {B : Frontier p}
  {E : Set (Sym2 T.V)} {O : Finset T.F} (C : Cone B E O) {x y : T.V}

def two : (Unit ⊕ Unit) ≃ Bool where
  toFun := Sum.elim (fun _ => true) (fun _ => false)
  invFun := fun b => if b then Sum.inl () else Sum.inr ()
  left_inv := by rintro (⟨⟩|⟨⟩) <;> rfl
  right_inv := by intro b; cases b <;> rfl

def newVertex : (C.S.V ⊕ Unit) ≃ (↥C.U ⊕ Bool) :=
  ((Equiv.sumCongr C.vertex (Equiv.refl Unit)).trans
    (Equiv.sumAssoc _ _ _)).trans (Equiv.sumCongr (Equiv.refl _) two)

def oldFace (t : T.F) : C.S.F ⊕ Bool :=
  if h : t ∈ O then .inl (C.face (.inl ⟨t,h⟩)) else .inr true

def rimFace (z : T.V) : C.S.F ⊕ Bool :=
  if h : z ∈ B.cycle.toFinset then .inl (C.face (.inr ⟨z,h⟩)) else .inr false

def inverseFace : C.S.F ⊕ Bool → Name T
  | .inl t => Sum.elim (fun u => .inl u.val) (fun z => .inr (.inl z.val)) (C.face.symm t)
  | .inr b => .inr (.inr b)

def table (hv : ∀ t ∈ O, ∀ j, T.triVerts t j ∈ B.D.inside ∪ B.D.boundary)
    (hx : x ∈ B.D.boundary) (hy : y ∈ B.D.boundary) (hne : x ≠ y) :
    SplitTable B E O x y where
  S := (C.plan hv hx hy hne).sphere
  U := C.U
  vertex := C.newVertex
  vertices := C.vertices
  edges := by
    intro u w
    let D := C.plan hv hx hy hne
    have ne (a : ↥C.U) : C.vertex.symm (Sum.inl a) ≠ D.a :=
      fun h => Sum.inl_ne_inr (C.vertex.symm.injective h)
    exact (D.ordinary (ne u) (ne w)).trans (C.edges u w)
  embed := fun z => .inl (C.embed z)
  same := by
    intro z hz u hu
    exact congrArg Sum.inl (C.same z hz u hu)
  old := C.oldFace
  strip := C.rimFace
  join := Sum.inr
  index := C.inverseFace
  old_id := by
    intro t ht
    simp [oldFace,ht,inverseFace]
  strip_id := by
    intro v hv'
    have hv'' := (B.on v).mp hv'
    simp [rimFace,hv'',inverseFace]
  join_id := fun _ => rfl
  old_verts := by
    intro t ht
    let D := C.plan hv hx hy hne
    change D.verts (C.oldFace t) = _
    rw [oldFace,dite_eq_left ht]
    funext j
    have hn : C.embed (T.triVerts t j) ≠ D.a := C.not_apex (hv t ht j)
    simp [Plan.verts,C.old,Plan.lift,hn]
    rfl
  strip_verts := by
    intro k
    let D := C.plan hv hx hy hne
    have he : C.rimFace (B.atIndex k) = .inl (C.stripAt k) := by
      rw [rimFace,dite_eq_left (List.mem_toFinset.mpr ((B.on _).mp (on_boundary B k)))]
      rfl
    have hh (b : Bool) : C.newVertex.symm (.inr b) = D.hub b := by cases b <;> rfl
    change D.verts (C.rimFace (B.atIndex k)) =
      ![C.newVertex.symm (Sum.inr (paintFan B x y (B.atIndex k))),Sum.inl (C.embed (B.atIndex (k+1))),
        Sum.inl (C.embed (B.atIndex k))]
    rw [hh]
    change D.verts (C.rimFace (B.atIndex k)) =
      ![D.hub (paintFan B x y (B.atIndex k)),Sum.inl (C.embed (B.atIndex (k+1))),
        Sum.inl (C.embed (B.atIndex k))]
    rw [he,Plan.verts,C.strip_eq]
    have hp : D.flag (C.stripAt k) = paintFan B x y (B.atIndex k) := C.strip_flag x y k
    have hn (i : ℕ) : C.embed (B.atIndex i) ≠ D.a := C.not_apex (Or.inr (on_boundary B i))
    rw [hp]
    funext j
    fin_cases j <;> simp [Plan.lift,hn,show C.apex = D.a from rfl]
  left := rfl
  right := rfl

end Cone

/-- Splitting the cone is valid for every two distinct cuts, including
adjacent cuts. The two new vertices and faces are constructed explicitly. -/
theorem vertex_splitting (T : PeriodicTriangulation) : VertexSplitting T := by
  intro p B E O hv C x hx y hy hne
  exact ⟨Cone.table C hv hx hy hne⟩

end
end FixedChart
