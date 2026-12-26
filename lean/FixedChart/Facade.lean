-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Block

@[expose] public section

/-! # Facial paths through the marked hub
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open SimpleGraph
open _root_.FixedChart.Count
namespace Block

variable {V : Type} {S : FiniteSphericalTriangulation} {h w : S.V}

/-- A triangle incident to the two marked vertices. The remaining
vertices of the graph are unconstrained. -/
structure Mark (S : FiniteSphericalTriangulation) (h w : S.V) where
  t : S.F
  j : Fin 3
  edge : side S w h t j

/-- The component of the complement of a block incident to an edge
from a block vertex to an opposite-color vertex. -/
structure Facet (Q : Cycle S.G h) (mark : Mark S h w)
    (ω : S.V → Bool) (c : Bool) where
  K : Set S.V
  block : MaxBlock S.G {v | ω v = c} K
  contains : Q.points ⊆ K
  P : Cycle S.G h
  inBlock : P.points ⊆ K
  bounds : ∀ x y, P.step x y ↔ boundary S (face S K mark.t) x y
  label : SphereLabel S
  active : label ∈ S.labelsOf ω
  tags : ∀ x y, taggedEdge S label x y ↔ P.step x y

theorem Cycle.out_iff {G : SimpleGraph V} {v : V} (Q : Cycle G v) (x : V) :
    Q.step v x ↔ x = Q.a := by
  constructor
  · rintro (h|h|h)
    · exact h.2
    · exact (Q.back.ne h.1.symm).elim
    · exact (Q.avoids (step_mem h).1).elim
  · exact fun h => Or.inl ⟨rfl,h⟩

theorem Cycle.in_iff {G : SimpleGraph V} {v : V} (Q : Cycle G v) (x : V) :
    Q.step x v ↔ x = Q.b := by
  constructor
  · rintro (h|h|h)
    · exact (Q.out.ne h.2).elim
    · exact h.1
    · exact (Q.avoids (step_mem h).2).elim
  · exact fun h => Or.inr (Or.inl ⟨h,rfl⟩)

/-- The face on the interior of a sector adjacent to an oriented
ray is numbered by its position going from the first ray to the
marked edge. The exterior face at that end is excluded. -/
structure Sweep (S : FiniteSphericalTriangulation) (h : S.V) (U : Set S.F)
    (v : ℕ → S.V) (N : ℕ) (tip : S.F) (forward : Bool) where
  cell : ℕ → S.F
  start : cell 0 ∉ U
  last : cell (N+1) = tip
  edge : ∀ k ≤ N, ∃ j, (if forward then side S h (v k) (cell (k+1)) j
                              else side S (v k) h (cell (k+1)) j) ∧
                        (S.oppSpoke (cell (k+1),j)).1 = cell k

theorem Sweep.transition {U F : Set S.F} {v : ℕ → S.V} {N : ℕ} {tip : S.F} {forward : Bool}
    (s : Sweep S h U v N tip forward) (ht : tip ∈ F) (hf : F ⊆ U) :
    ∃ k ≤ N, if forward then boundary S F h (v k) else boundary S F (v k) h := by
  have hlast : ∃ i, s.cell i ∈ F := ⟨N+1, s.last.symm ▸ ht⟩
  let i := Nat.find hlast
  have hi : s.cell i ∈ F := Nat.find_spec hlast
  have hb : i ≤ N+1 := Nat.find_min' hlast (s.last.symm ▸ ht)
  have h0 : i ≠ 0 := fun h => s.start (hf (h ▸ hi))
  have hprev : s.cell (i-1) ∉ F := Nat.find_min hlast (by omega : i-1 < i)
  obtain ⟨j,hj,he⟩ := s.edge (i-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hj he
  refine ⟨i-1,by omega,?_⟩
  split at hj <;> rename_i h
  · rw [ite_eq_left h]
    exact ⟨s.cell i,j,hj,hi,by rwa [he]⟩
  · rw [ite_eq_right h]
    exact ⟨s.cell i,j,hj,hi,by rwa [he]⟩

end Block

end
end FixedChart
