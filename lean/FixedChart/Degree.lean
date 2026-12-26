-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Finite
public import FixedChart.Annulus

@[expose] public section

set_option autoImplicit false

open BulkTransport PercolationRSW
open scoped Classical

namespace FixedChart
noncomputable section

namespace RingCount

/-- A fundamental face and two vertex indices determine an edge displacement.
At each vertex these codes give distinct slots for all its neighbors. -/
theorem degree_slots (T : PeriodicTriangulation) :
    ∃ (Δ : ℕ) (slot : T.V → T.V → Fin Δ), 0 < Δ ∧
      ∀ v u w, T.G.Adj v u → T.G.Adj v w → slot v u = slot v w → u = w := by
  let Code := ↥(T.fundFaces) × Fin 3 × Fin 3
  let disp (p : Code) : ℂ :=
    T.pos (T.triVerts p.1.val p.2.2) - T.pos (T.triVerts p.1.val p.2.1)
  have hex (v u : T.V) (h : T.G.Adj v u) :
      ∃ p : Code, T.pos u = T.pos v + disp p := by
    obtain ⟨⟨t, j⟩, ⟨hv, hu⟩, _⟩ := T.edge_two_faces h
    obtain ⟨⟨a, f⟩, ⟨hf, hs⟩, _⟩ := T.fundFaces_tile t
    change T.triVerts t (j + 1) = v at hv
    change T.triVerts t (j + 2) = u at hu
    change T.shiftF a f = t at hs
    refine ⟨(⟨f, hf⟩, j + 1, j + 2), ?_⟩
    rw [← hu, ← hv, ← hs]
    simp only [disp, T.shiftF_verts, T.shiftV_pos]
    abel
  obtain ⟨t₀, ht₀⟩ := T.fundFaces_nonempty
  let dummy : Code := (⟨t₀, ht₀⟩, 0, 0)
  let e := Fintype.equivFin Code
  let slot (v u : T.V) : Fin (Fintype.card Code) :=
    if h : T.G.Adj v u then e (hex v u h).choose else e dummy
  refine ⟨Fintype.card Code, slot, Fintype.card_pos_iff.mpr ⟨dummy⟩, ?_⟩
  intro v u w hu hw he
  simp only [slot, dite_eq_left hu, dite_eq_left hw] at he
  have hc : (hex v u hu).choose = (hex v w hw).choose := e.injective he
  apply T.pos_injective
  rw [(hex v u hu).choose_spec, (hex v w hw).choose_spec, hc]

/-- The directed edges of a cyclic vertex list, including its closing edge. -/
def OnEdge {T : PeriodicTriangulation} (P : List T.V) (u v : T.V) : Prop :=
  ∃ i : Fin P.length, P[i.val] = u ∧
    P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt i.isLt)) = v

/-- Every rim vertex has an outgoing directed edge of the primal graph. -/
theorem edge_exists {T : PeriodicTriangulation} {η : T.V → Bool}
    {l : T.Label} {c : Bool} {P : List T.V} {v : T.V}
    (hp : T.IsRimOfLabel η c l P) (hv : v ∈ P) :
    ∃ u : T.V, OnEdge (T := T) P v u ∧ T.G.Adj v u := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hv
  let i : Fin P.length := ⟨n, hn⟩
  exact ⟨_, ⟨i, rfl, rfl⟩, hp.2.1.2.2 i⟩

/-- The right-hand face of a directed rim edge is tagged by its label.
Its positive boundary orientation traverses the edge in reverse. -/
private theorem edge_tag {T : PeriodicTriangulation} {η : T.V → Bool}
    {l : T.Label} {c : Bool} {P : List T.V} {u v : T.V}
    (hp : T.IsRimOfLabel η c l P) (he : OnEdge (T := T) P u v) :
    T.G.Adj v u ∧ ∃ p : T.F × Fin 3,
      (T.triVerts p.1 (p.2 + 1) = v ∧ T.triVerts p.1 (p.2 + 2) = u) ∧
      p.1 ∈ faces T l := by
  obtain ⟨i, rfl, rfl⟩ := he
  obtain ⟨t, j, hu, hv, ht, hj, hc⟩ := hp.2.2.2.1 i
  exact ⟨(hp.2.1.2.2 i).symm, (t, j), ⟨hv, hu⟩,
    faces_iff.mpr ⟨ht, j, hj, hc⟩⟩

/-- A directed primal edge determines the rim label in a fixed coloring. -/
theorem edge_unique {T : PeriodicTriangulation} {η : T.V → Bool}
    {l k : T.Label} {c d : Bool} {P Q : List T.V} {u v : T.V}
    (hp : T.IsRimOfLabel η c l P) (hq : T.IsRimOfLabel η d k Q)
    (hep : OnEdge (T := T) P u v) (heq : OnEdge (T := T) Q u v) : l = k := by
  obtain ⟨hvu, a, ha, hla⟩ := edge_tag hp hep
  obtain ⟨_, b, hb, hkb⟩ := edge_tag hq heq
  obtain ⟨_, _, hunique⟩ := T.edge_two_faces hvu
  have hab : a = b := (hunique a ha).trans (hunique b hb).symm
  subst b
  exact BulkTransport.Dual.face_unique hp.1 hq.1 hla hkb

end RingCount

end
end FixedChart
