-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Chain
public import FixedChart.Selection

@[expose] public section

/-! # Triangles of the disk and of a split cone
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open Block Chain
variable {T : PeriodicTriangulation} {p : Patch T} {B : Frontier p} {A : Diagram B}

/-- Disk data before coning. The oriented boundary of the right disk
is the crosscut followed by the old boundary interval in reverse. -/
structure DiskCells (A : Diagram B) where
  old : Finset T.F
  contains : p.w.support ⊆ old
  vertices : ∀ t ∈ old, ∀ j, T.triVerts t j ∈ B.D.inside ∪ B.D.boundary
  sub : ∀ P (g : Excursion B.D P) (hg : Deep g), (A.regions P g hg).side.cells ⊆ (old : Set T.F)
  identity : ∀ P (g : Excursion B.D P) (hg : Deep g) (f : T.V → T.V → ℤ),
    let I := A.regions P g hg
    (∑ t ∈ old.filter (fun t => t ∈ I.side.cells), triangle f (T.triVerts t)) =
      walk f g.w.support - across f I.atPos I.len

/-- Cyclic interval of oriented edges from x, inclusive, to y, exclusive. -/
def betweenCuts (B : Frontier p) (x y z : T.V) : Prop :=
  ∃ (s n k : ℕ), n < B.cycle.length ∧ k < n ∧ B.atIndex s = x ∧
    B.atIndex (s+n) = y ∧ B.atIndex (s+k) = z

abbrev Name (T : PeriodicTriangulation) := T.F ⊕ (T.V ⊕ Bool)

/-- Face table for the elementary operation of splitting the vertex of a
cone. Entering a fan moves between consecutive neighbors in the link.
The cut edges each have a triangular face with the two new vertices. -/
structure Insertion (D : DiskCells A) (C : Cap p) (x y : T.V) where
  copy : Copy A C
  old : T.F → C.sphere.F
  strip : T.V → C.sphere.F
  join : Bool → C.sphere.F
  index : C.sphere.F → Name T
  old_id : ∀ t ∈ D.old, index (old t) = Sum.inl t
  strip_id : ∀ v ∈ B.D.boundary, index (strip v) = Sum.inr (Sum.inl v)
  join_id : ∀ b, index (join b) = Sum.inr (Sum.inr b)
  old_verts : ∀ t ∈ D.old, C.sphere.verts (old t) = C.up ∘ T.triVerts t
  strip_verts : ∀ k : ℕ, C.sphere.verts (strip (B.atIndex k)) =
    ![C.hub (if betweenCuts B x y (B.atIndex k) then false else true),
      C.up (B.atIndex (k+1)), C.up (B.atIndex k)]
  left : C.sphere.verts (join true) = ![C.hub true,C.hub false,C.up x]
  right : C.sphere.verts (join false) = ![C.hub true,C.up y,C.hub false]

namespace Insertion
variable {C : Cap p} {x y : T.V} {D : DiskCells A} {P : List T.V}
  {g : Excursion B.D P}

def patch (J : Insertion D C x y) (I : Sector B g) : Finset C.sphere.F :=
  ((D.old.filter (fun t => t ∈ I.side.cells)).image J.old ∪
    ((Finset.range I.len).image (fun k => J.strip (I.atPos k)))) ∪
      {J.join true,J.join false}

theorem mark_side (J : Insertion D C x y) :
    side C.sphere (C.hub false) (C.hub true) (J.join true) 2 := by
  rw [side,J.left]
  exact ⟨rfl,rfl⟩

def mark (J : Insertion D C x y) : Mark C.sphere (C.hub true) (C.hub false) :=
  ⟨J.join true,2,J.mark_side⟩

theorem mark_opp (J : Insertion D C x y) :
    (C.sphere.oppSpoke (J.mark.t,J.mark.j)).1 = J.join false := by
  let d := C.sphere.oppSpoke (J.mark.t,J.mark.j)
  have h₁ : C.sphere.verts d.1 (d.2+1) = C.sphere.verts (J.join false) (1+1) := by
    unfold d
    rw [C.sphere.oppSpoke_verts_1,J.mark.edge.1,J.right]
    rfl
  have h₂ : C.sphere.verts d.1 (d.2+2) = C.sphere.verts (J.join false) (1+2) := by
    unfold d
    rw [C.sphere.oppSpoke_verts_2,J.mark.edge.2,J.right]
    rfl
  exact (C.sphere.oriented_edge_unique (j₂ := 1) h₁ h₂).1

end Insertion

end
end FixedChart
