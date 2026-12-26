-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Insertion

@[expose] public section

/-! # Inheritance of ordinary edges in a split cone
Version 1. -/

set_option autoImplicit false

open PercolationRSW
open scoped Classical

namespace FixedChart
noncomputable section

open Chain Block

variable {T : PeriodicTriangulation} {p : Patch T} {B : Frontier p} {A : Diagram B}
  {C : Cap p} {x y : T.V} {D : DiskCells A} {P : List T.V} {g : Excursion B.D P}

/-- Every side of a cell belongs to the closed region, in either orientation. -/
private theorem sideEdge_of_cell {S : Set T.F} {f : T.F} (hf : f ∈ S) (k : Fin 3) :
    sideEdge T S (T.triVerts f (k + 2)) (T.triVerts f (k + 1)) := by
  have hadj := T.tri_adj f (k + 2) (k + 1)
    (PeriodicTriangulation.fin3_add2_ne_add1 k)
  obtain ⟨_, _, huniq⟩ := T.edge_two_faces hadj.symm
  have mem (d : T.F × Fin 3)
      (h₁ : T.triVerts d.1 (d.2 + 1) = T.triVerts f (k + 1))
      (h₂ : T.triVerts d.1 (d.2 + 2) = T.triVerts f (k + 2)) :
      d.1 ∈ S := by
    have hd : d = (f, k) :=
      (huniq d ⟨h₁, h₂⟩).trans (huniq (f, k) ⟨rfl, rfl⟩).symm
    rw [hd]
    exact hf
  intro t j h
  rcases h with ⟨h₂, h₁⟩ | ⟨h₂, h₁⟩
  · exact Or.inl (mem (t, j) h₁ h₂)
  · obtain ⟨ha, hb⟩ := BulkTransport.Dual.opposite T (t, j)
    exact Or.inr (mem (T.oppSpoke (t, j)) (ha.trans h₂) (hb.trans h₁))

/-- In a triangle beginning with a hub, a side with two retained endpoints
must be the side opposite that hub. -/
private theorem hub_base (C : Cap p) {u v : T.V}
    (hu : u ∈ C.retained) (hv : v ∈ C.retained)
    {t : C.sphere.F} {b : Bool} {a d : C.sphere.V} {k : Fin 3}
    (ht : C.sphere.verts t = ![C.hub b, a, d])
    (h : Block.side C.sphere (C.up u) (C.up v) t k) :
    d = C.up u ∧ a = C.up v := by
  rw [Block.side, ht] at h
  fin_cases k
  · exact h
  · exact (C.up_ne hu b h.1.symm).elim
  · exact (C.up_ne hv b h.2.symm).elim

/-- Every ordinary side of the spherical patch is an edge of the original
closed right side of the crosscut. -/
theorem Insertion.inherited (J : Insertion D C x y) (P : List T.V)
    (g : Excursion B.D P) (hg : Deep g) :
    let I := A.regions P g hg
    ∀ u ∈ C.retained, ∀ v ∈ C.retained, ∀ t ∈ J.patch I, ∀ k,
      Block.side C.sphere (C.up u) (C.up v) t k → sideEdge T I.side.cells u v := by
  intro I u hu v hv t ht k h
  simp only [Insertion.patch, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with (⟨f, ⟨hf, hs⟩, rfl⟩ | ⟨i, hi, rfl⟩) | (rfl | rfl)
  · have hret (j : Fin 3) : T.triVerts f j ∈ C.retained :=
      (J.copy.vertices _).mpr (D.vertices f hf j)
    rw [Block.side, J.old_verts f hf] at h
    rw [← C.up_inj (hret (k + 2)) hu h.1, ← C.up_inj (hret (k + 1)) hv h.2]
    exact sideEdge_of_cell (T := T) hs k
  · have hret (n : ℕ) : B.atIndex n ∈ C.retained :=
      (J.copy.vertices _).mpr (Or.inr (B.at_mem n))
    have hb := hub_base C hu hv (J.strip_verts (I.start + i)) h
    rw [← C.up_inj (hret (I.start + i)) hu hb.1,
      ← C.up_inj (hret (I.start + i + 1)) hv hb.2]
    exact I.outsideEdges i hi
  · have hb := hub_base C hu hv J.left h
    exact (C.up_ne hv false hb.2.symm).elim
  · have hb := hub_base C hu hv J.right h
    exact (C.up_ne hu false hb.1.symm).elim

end
end FixedChart
