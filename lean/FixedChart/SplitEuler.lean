-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Defs
public import FixedChart.Splitting
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

/-! # Counting darts in the split triangulation
Version 1. -/

open PercolationRSW

namespace FixedChart
noncomputable section

namespace Splitting

variable {V F : Type} [Fintype V] [Fintype F]

theorem count_edges (v : F → Fin 3 → V) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hinj : Function.Injective (side v))
    (h : ∀ u w, G.Adj u w ↔ ∃ d, side v d = (u,w)) :
    3 * Fintype.card F = 2 * G.edgeFinset.card := by
  classical
  let f : F × Fin 3 → G.Dart := fun d =>
    ⟨side v d, (h _ _).mpr ⟨d, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro d e hde
      exact hinj (congrArg (fun a : G.Dart => (a.fst, a.snd)) hde)
    · intro a
      obtain ⟨d, hd⟩ := (h a.fst a.snd).mp a.adj
      exact ⟨d, SimpleGraph.Dart.ext _ _ hd⟩
  let e : F × Fin 3 ≃ G.Dart := Equiv.ofBijective f hf
  let byVertex : G.Dart ≃ (Σ u : V, ↥(G.neighborFinset u)) :=
    { toFun := fun a =>
        ⟨a.fst, ⟨a.snd, (G.mem_neighborFinset a.fst a.snd).mpr a.adj⟩⟩
      invFun := fun p =>
        ⟨(p.1, p.2.val), (G.mem_neighborFinset p.1 p.2.val).mp p.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    3 * Fintype.card F = Fintype.card (F × Fin 3) := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
    _ = Fintype.card (Σ u : V, ↥(G.neighborFinset u)) :=
      Fintype.card_congr (e.trans byVertex)
    _ = ∑ u : V, G.degree u := by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_coe, SimpleGraph.degree]
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges

variable {S : FiniteSphericalTriangulation}

theorem plan_euler (D : Plan S) (G : SimpleGraph (S.V ⊕ Unit)) [DecidableRel G.Adj]
    (hinj : Function.Injective (side D.verts))
    (h : ∀ u w, G.Adj u w ↔ ∃ d, side D.verts d = (u,w)) :
    Fintype.card (S.V ⊕ Unit) + Fintype.card (S.F ⊕ Bool) =
      G.edgeFinset.card + 2 := by
  have hold_inj : Function.Injective (side S.verts) := by
    rintro ⟨t, i⟩ ⟨s, j⟩ heq
    simp only [side, Prod.mk.injEq] at heq
    obtain ⟨ht, hi⟩ := S.oriented_edge_unique heq.1 heq.2
    exact Prod.ext ht hi
  have hold_adj : ∀ u w, S.G.Adj u w ↔ ∃ d, side S.verts d = (u,w) := by
    intro u w
    constructor
    · intro huw
      obtain ⟨t, j, hu, hw⟩ := S.edge_covered huw
      exact ⟨(t,j), Prod.ext hu hw⟩
    · rintro ⟨⟨t, j⟩, heq⟩
      simp only [side, Prod.mk.injEq] at heq
      rw [← heq.1, ← heq.2]
      exact S.verts_adj t (j + 1) (j + 2) (by fin_cases j <;> decide)
  have hold := count_edges S.verts S.G hold_inj hold_adj
  have hnew := count_edges D.verts G hinj h
  have heuler := S.euler_sphere
  simp only [Fintype.card_sum, Fintype.card_bool,
    show Fintype.card Unit = 1 by decide] at hnew ⊢
  omega

end Splitting
end
end FixedChart
