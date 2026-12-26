-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import FixedChart.Defs

@[expose] public section

/-! # Finite color prescriptions and uniqueness of a rim label
Version 1. -/

open BulkTransport PercolationRSW
open scoped Classical

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation} {ω η : T.V → Bool} {l : T.Label}

/-- The colors of the vertices of all triangles incident to the finite wall
determine its activity, its rims and its displacement field. -/
theorem rim_support (hl : T.IsActiveLabel ω l) :
    ∃ s : Finset T.V, ∀ η : T.V → Bool, (∀ v ∈ s, η v = ω v) →
      T.IsActiveLabel η l ∧
      (∀ (c : Bool) (P : List T.V),
        T.IsRimOfLabel η c l P ↔ T.IsRimOfLabel ω c l P) ∧
      T.VfieldInf (fun _ => 1) η l = T.VfieldInf (fun _ => 1) ω l := by
  let s : Finset T.V := (l.1.biUnion Sym2.toFinset).biUnion fun t =>
    Finset.univ.image (T.triVerts t)
  refine ⟨s, ?_⟩
  intro η hη
  have hface (t : T.F) (ht : T.vertexOnDualSet l.1 t) (a : Fin 3) :
      η (T.triVerts t a) = ω (T.triVerts t a) := by
    obtain ⟨j, hj⟩ := ht
    have hm : t ∈ l.1.biUnion Sym2.toFinset :=
      Finset.mem_biUnion.mpr ⟨_, hj, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩
    exact hη _ (Finset.mem_biUnion.mpr
      ⟨t, hm, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩)
  have ha : T.IsActiveLabel η l := by
    refine ⟨hl.1, ?_, hl.2.2⟩
    intro e he
    obtain ⟨d, rfl, hd⟩ := hl.2.1 e he
    have ht : T.vertexOnDualSet l.1 d.1 := ⟨d.2, he⟩
    refine ⟨d, rfl, ?_⟩
    rw [hface d.1 ht (d.2 + 1), hface d.1 ht (d.2 + 2)]
    exact hd
  refine ⟨ha, ?_, ?_⟩
  · intro c P
    have hagree {ξ : T.V → Bool} (hr : T.IsRimOfLabel ξ c l P)
        (v : T.V) (hv : v ∈ P) : η v = ω v := by
      obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hv
      obtain ⟨t, j, hx, _, ht, _⟩ := hr.2.2.2.1 ⟨n, hn⟩
      have he := hface t ht (j + 2)
      rw [hx] at he
      exact he
    constructor
    · intro hr
      refine ⟨hl, hr.2.1, ?_, hr.2.2.2⟩
      intro v hv
      exact (hagree hr v hv).symm.trans (hr.2.2.1 v hv)
    · intro hr
      refine ⟨ha, hr.2.1, ?_, hr.2.2.2⟩
      intro v hv
      exact (hagree hr v hv).trans (hr.2.2.1 v hv)
  · have hz : T.Zval η l = T.Zval ω l := by
      funext t
      simp [PeriodicTriangulation.Zval, ha, hl]
    simp only [PeriodicTriangulation.VfieldInf, PeriodicTriangulation.UfieldInf,
      PeriodicTriangulation.QfieldInf, hz]

/-- A directed rim determines its label in a fixed coloring. -/
theorem same_rim_label {c₁ c₂ : Bool} {P : List T.V} {k : T.Label}
    (hl : T.IsRimOfLabel ω c₁ l P) (hk : T.IsRimOfLabel ω c₂ k P) :
    l = k := by
  let i : Fin P.length := ⟨0, lt_of_lt_of_le (by decide : 0 < (3 : ℕ)) hl.2.1.1⟩
  obtain ⟨t, j, hx, hy, ht, hj, hc⟩ := hl.2.2.2.1 i
  obtain ⟨u, a, hx', hy', hu, ha, hc'⟩ := hk.2.2.2.1 i
  obtain ⟨_, _, huniq⟩ := T.edge_two_faces (hl.2.1.2.2 i).symm
  have he : (t, j) = (u, a) :=
    (huniq (t, j) ⟨hy, hx⟩).trans (huniq (u, a) ⟨hy', hx'⟩).symm
  have htu : t = u := (Prod.mk.inj he).1
  subst u
  exact BulkTransport.Dual.face_unique hl.1 hk.1 (t := t)
    (faces_iff.mpr ⟨ht, j, hj, hc⟩)
    (faces_iff.mpr ⟨hu, a, ha, hc'⟩)

end
end FixedChart
