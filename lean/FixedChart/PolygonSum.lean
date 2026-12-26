-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import FixedChart.Defs
public import FixedChart.Winding
public import Mathlib

@[expose] public section

/-! # Discrete Green identity from oriented edge jumps
Version 1.
-/

set_option autoImplicit false

open PercolationRSW
open scoped Classical

namespace FixedChart
noncomputable section
namespace Winding

open Chain

/-- The directed side of a given spoke occurs exactly once among
the clockwise sides of its face and nowhere else. -/
private theorem side_sum {T : PeriodicTriangulation} (K : Finset T.F)
    (d : T.F × Fin 3) :
    (∑ s ∈ K, ∑ k : Fin 3,
      test (T.triVerts d.1 (d.2 + 2)) (T.triVerts d.1 (d.2 + 1))
        (T.triVerts s (k + 2)) (T.triVerts s (k + 1))) =
      if d.1 ∈ K then (1 : ℤ) else 0 := by
  obtain ⟨_, _, huniq⟩ := T.edge_two_faces
    (T.tri_adj d.1 (d.2 + 2) (d.2 + 1)
      (PeriodicTriangulation.fin3_add2_ne_add1 d.2)).symm
  calc
    _ = ∑ e ∈ K ×ˢ (Finset.univ : Finset (Fin 3)),
        (if d = e then (1 : ℤ) else 0) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases he : d = (s, k)
      · rw [he]
        simp [test]
      · rw [ite_eq_right he]
        unfold test
        apply ite_eq_right
        intro hv
        exact he ((huniq d ⟨rfl, rfl⟩).trans
          (huniq (s, k) ⟨hv.2, hv.1⟩).symm)
    _ = _ := by
      rw [Finset.sum_ite_eq _ d]
      simp only [Finset.mem_product, Finset.mem_univ, and_true]

/-- The two orientations of a side are counted by its own face
and the face across its spoke. -/
private theorem side_flux {T : PeriodicTriangulation} (K : Finset T.F)
    (d : T.F × Fin 3) :
    (∑ s ∈ K, triangle
      (test (T.triVerts d.1 (d.2 + 2)) (T.triVerts d.1 (d.2 + 1)))
      (T.triVerts s)) =
      (if d.1 ∈ K then (1 : ℤ) else 0) -
      (if (T.oppSpoke d).1 ∈ K then 1 else 0) := by
  have hrev := side_sum (T := T) K (T.oppSpoke d)
  obtain ⟨h₁, h₂⟩ := BulkTransport.Dual.opposite T d
  rw [h₂, h₁] at hrev
  have hedge (u v x y : T.V) :
      edge (test u v) x y = test u v x y - test v u x y := by
    by_cases h : y = u <;> simp [edge, test, h]
  simp only [triangle, hedge, Finset.sum_sub_distrib]
  rw [side_sum (T := T) K d, hrev]

/-- Both orientations of every graph edge with endpoints in `S`. -/
private def directedEdges {V : Type} (G : SimpleGraph V) (S : Finset V) :
    Finset (V × V) :=
  (S ×ˢ S).filter (fun e => G.Adj e.1 e.2)

private theorem mem_directedEdges {V : Type} {G : SimpleGraph V}
    {S : Finset V} {e : V × V} :
    e ∈ directedEdges G S ↔ (e.1 ∈ S ∧ e.2 ∈ S) ∧ G.Adj e.1 e.2 := by
  rw [directedEdges, Finset.mem_filter, Finset.mem_product]

/-- Evaluation of an arbitrary weight on a pair in a finite set
by the elementary directed tests on that set. -/
private theorem test_eval {V : Type} (D : Finset (V × V))
    (f : V → V → ℤ) {x y : V} (h : (x, y) ∈ D) :
    (∑ e ∈ D, f e.1 e.2 * test e.1 e.2 x y) = f x y := by
  rw [Finset.sum_eq_single_of_mem (x, y) h]
  · simp [test]
  · intro e _ he
    have hne : ¬ (x = e.1 ∧ y = e.2) :=
      fun h' => he (Prod.ext h'.1.symm h'.2.symm)
    unfold test
    rw [ite_eq_right hne, mul_zero]

private theorem edge_expansion {V : Type} {G : SimpleGraph V}
    {S : Finset V} (f : V → V → ℤ) {x y : V}
    (h : G.Adj x y) (hx : x ∈ S) (hy : y ∈ S) :
    edge f x y = ∑ e ∈ directedEdges G S,
      f e.1 e.2 * edge (test e.1 e.2) x y := by
  have hxy : (x, y) ∈ directedEdges G S :=
    mem_directedEdges.mpr ⟨⟨hx, hy⟩, h⟩
  have hyx : (y, x) ∈ directedEdges G S :=
    mem_directedEdges.mpr ⟨⟨hy, hx⟩, h.symm⟩
  simp only [edge, mul_sub, Finset.sum_sub_distrib]
  rw [test_eval _ f hxy, test_eval _ f hyx]

/-- A walk supported in `S` can be evaluated by summing its
elementary currents over the directed edges in `S`. -/
private theorem walk_expansion {V : Type} {G : SimpleGraph V}
    {a b : V} (w : G.Walk a b) (S : Finset V) (f : V → V → ℤ)
    (hs : ∀ x ∈ w.support, x ∈ S) :
    walk f w.support = ∑ e ∈ directedEdges G S,
      f e.1 e.2 * walk (test e.1 e.2) w.support := by
  revert hs
  induction w with
  | nil =>
    intro _
    simp [SimpleGraph.Walk.support_nil, walk]
  | @cons x y z h w ih =>
    intro hs
    rw [SimpleGraph.Walk.support_cons] at hs ⊢
    have hx : x ∈ S := hs x (by simp)
    have ht : ∀ u ∈ w.support, u ∈ S :=
      fun u hu => hs u (List.mem_cons_of_mem x hu)
    have hy : y ∈ S := ht y w.start_mem_support
    have hcons (g : V → V → ℤ) :
        walk g (x :: w.support) = edge g x y + walk g w.support := by
      have hw : w.support = y :: w.support.tail := by cases w <;> rfl
      rw [hw, walk]
    simp only [hcons, mul_add, Finset.sum_add_distrib]
    rw [edge_expansion f h hx hy, ih ht]

/-- The edge jump identity determines the entire current as the
sum of the clockwise boundaries of the faces in `K`. -/
theorem from_jumps {T : PeriodicTriangulation} {a b : T.V} (q r : T.G.Walk a b)
    (K : Finset T.F)
    (h : ∀ t j, current q r (Chain.test (T.triVerts t (j+2)) (T.triVerts t (j+1))) =
      (if t ∈ K then (1:ℤ) else 0) - (if (T.oppSpoke (t,j)).1 ∈ K then 1 else 0)) :
    ∀ f, current q r f = ∑ t ∈ K, Chain.triangle f (T.triVerts t) := by
  have htest (u v : T.V) (huv : T.G.Adj u v) :
      current q r (test u v) = ∑ t ∈ K, triangle (test u v) (T.triVerts t) := by
    obtain ⟨⟨t, j⟩, ⟨hv, hu⟩, _⟩ := T.edge_two_faces huv.symm
    change T.triVerts t (j + 2) = u at hu
    change T.triVerts t (j + 1) = v at hv
    rw [← hu, ← hv]
    exact (h t j).trans (side_flux (T := T) K (t, j)).symm
  let S : Finset T.V :=
    (q.support.toFinset ∪ r.support.toFinset) ∪
      K.biUnion (fun t => Finset.univ.image (T.triVerts t))
  have hq (x : T.V) (hx : x ∈ q.support) : x ∈ S :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inl (List.mem_toFinset.mpr hx))))
  have hr (x : T.V) (hx : x ∈ r.support) : x ∈ S :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
      (Or.inr (List.mem_toFinset.mpr hx))))
  have hK (t : T.F) (ht : t ∈ K) (j : Fin 3) : T.triVerts t j ∈ S :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
      ⟨t, ht, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩))
  intro f
  calc
    current q r f =
        ∑ e ∈ directedEdges T.G S,
          f e.1 e.2 * current q r (test e.1 e.2) := by
      simp only [current, mul_sub, Finset.sum_sub_distrib]
      rw [walk_expansion q S f hq, walk_expansion r S f hr]
    _ = ∑ e ∈ directedEdges T.G S, ∑ t ∈ K,
        f e.1 e.2 * triangle (test e.1 e.2) (T.triVerts t) := by
      refine Finset.sum_congr rfl fun e he => ?_
      have ha : T.G.Adj e.1 e.2 := (mem_directedEdges.mp he).2
      rw [htest e.1 e.2 ha, Finset.mul_sum]
    _ = ∑ t ∈ K, ∑ e ∈ directedEdges T.G S,
        f e.1 e.2 * triangle (test e.1 e.2) (T.triVerts t) :=
      Finset.sum_comm
    _ = ∑ t ∈ K, triangle f (T.triVerts t) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [triangle, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (edge_expansion f
        (T.tri_adj t (j + 2) (j + 1)
          (PeriodicTriangulation.fin3_add2_ne_add1 j))
        (hK t ht (j + 2)) (hK t ht (j + 1))).symm

end Winding
end
end FixedChart
