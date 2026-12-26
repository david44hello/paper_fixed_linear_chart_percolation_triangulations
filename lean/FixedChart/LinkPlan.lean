-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Turning

@[expose] public section

/-! # Construction of a splitting plan on the link of the cone
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Cone
open Splitting
variable {T : PeriodicTriangulation} {p : Patch T} {B : Frontier p}
  {E : Set (Sym2 T.V)} {O : Finset T.F} (C : Cone B E O) {x y : T.V}

def apex := C.vertex.symm (.inr ())

theorem embed_valid {z : T.V} (hz : z ∈ B.D.inside ∪ B.D.boundary) :
    C.vertex (C.embed z) = Sum.inl ⟨z,(C.vertices z).mpr hz⟩ := by
  have h := (C.vertices z).mpr hz
  rw [C.same z h ⟨z,h⟩ rfl,Equiv.apply_symm_apply]

theorem not_apex {z : T.V} (hz : z ∈ B.D.inside ∪ B.D.boundary) :
    C.embed z ≠ C.apex := by
  intro h
  have he := C.embed_valid hz
  rw [h,apex,Equiv.apply_symm_apply] at he
  contradiction

theorem inject_boundary : Set.InjOn C.embed B.D.boundary := by
  intro u hu v hv h
  have he := congrArg C.vertex h
  rw [C.embed_valid (Or.inr hu),C.embed_valid (Or.inr hv)] at he
  exact congrArg Subtype.val (Sum.inl.inj he)

def stripAt (k : ℕ) : C.S.F := C.face (.inr ⟨B.atIndex k,
  List.mem_toFinset.mpr ((B.on _).mp (on_boundary B k))⟩)

theorem strip_eq (k : ℕ) : C.S.verts (C.stripAt k) =
    ![C.apex,C.embed (B.atIndex (k+1)),C.embed (B.atIndex k)] := C.link k _ rfl

theorem neighbor (hx : x ∈ B.D.boundary) : C.S.G.Adj C.apex (C.embed x) := by
  obtain ⟨k,_,rfl⟩ := index_at 0 hx
  have h := C.S.verts_adj (C.stripAt (0+k)) 0 2 (by decide)
  rw [C.strip_eq] at h
  exact h

def flag (x y : T.V) (t : C.S.F) :=
  Sum.elim (fun _ => true) (fun v => paintFan B x y v.val) (C.face.symm t)

theorem strip_flag (x y : T.V) (k : ℕ) :
    C.flag x y (C.stripAt k) = paintFan B x y (B.atIndex k) := by
  rw [flag,stripAt,Equiv.symm_apply_apply]
  rfl

theorem strip_opp (k : ℕ) :
    C.S.oppSpoke (C.stripAt k,2) = (C.stripAt (k+1),1) := by
  have h := Plan.opp (S := C.S) (C.stripAt k,2)
  have eq : side C.S.verts (C.S.oppSpoke (C.stripAt k,2)) =
      side C.S.verts (C.stripAt (k+1),1) := by
    rw [h]
    simp only [side,C.strip_eq]
    rfl
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  exact Prod.ext (C.S.oriented_edge_unique a b).1 (C.S.oriented_edge_unique a b).2

theorem outgoing (hv : ∀ t ∈ O, ∀ j, T.triVerts t j ∈ B.D.inside ∪ B.D.boundary)
    (d : C.S.F × Fin 3) (h : (side C.S.verts d).1 = C.apex) :
    ∃ k, d = (C.stripAt k,2) := by
  obtain ⟨t,j⟩ := d
  obtain ⟨u,rfl⟩ := C.face.surjective t
  change C.S.verts (C.face u) (j+1) = C.apex at h
  rcases u with t | v
  · rw [C.old] at h
    exact (C.not_apex (hv _ t.property _) h).elim
  obtain ⟨k,_,hk⟩ := index_at 0 ((B.on v.val).mpr (List.mem_toFinset.mp v.property))
  have he : C.face (Sum.inr v) = C.stripAt (0+k) :=
    congrArg C.face (congrArg Sum.inr (Subtype.ext hk.symm))
  rw [he,C.strip_eq] at h
  refine ⟨0+k,Prod.ext he ?_⟩
  change j = 2
  fin_cases j
  · exact (C.not_apex (Or.inr (on_boundary B (0+k+1))) h).elim
  · exact (C.not_apex (Or.inr (on_boundary B (0+k))) h).elim
  · rfl

def plan (hv : ∀ t ∈ O, ∀ j, T.triVerts t j ∈ B.D.inside ∪ B.D.boundary)
    (hx : x ∈ B.D.boundary) (hy : y ∈ B.D.boundary) (hne : x ≠ y) : Plan C.S where
  a := C.apex
  x := C.embed x
  y := C.embed y
  ax := C.neighbor hx
  ay := C.neighbor hy
  xy := fun he => hne (C.inject_boundary hx hy he)
  flag := C.flag x y
  turns := by
    intro d h
    obtain ⟨k,rfl⟩ := C.outgoing hv d h
    simp only [C.strip_opp,C.strip_flag]
    change (C.S.verts (C.stripAt k) 1 = C.embed x ∧ _ ∧ _) ∨
      (C.S.verts (C.stripAt k) 1 = C.embed y ∧ _ ∧ _) ∨
      (C.S.verts (C.stripAt k) 1 ≠ C.embed x ∧ C.S.verts (C.stripAt k) 1 ≠ C.embed y ∧ _)
    rw [C.strip_eq]
    rcases fan_turn hx hy hne k with ⟨hz,ha,hb⟩ | ⟨hz,ha,hb⟩ | ⟨hz,hw,he⟩
    · exact Or.inl ⟨congrArg C.embed hz,ha,hb⟩
    · exact Or.inr (Or.inl ⟨congrArg C.embed hz,ha,hb⟩)
    · exact Or.inr (Or.inr ⟨fun e => hz (C.inject_boundary (on_boundary B _) hx e),
        fun e => hw (C.inject_boundary (on_boundary B _) hy e),he⟩)

end Cone
end
end FixedChart
