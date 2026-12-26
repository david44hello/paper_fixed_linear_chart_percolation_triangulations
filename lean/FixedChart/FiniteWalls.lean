-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Defs
public import FixedChart.Wall

@[expose] public section

/-! # Finiteness of occupied walls from finite monochromatic clusters

Version 1.
-/

set_option autoImplicit false

open PercolationRSW SimpleGraph
open scoped Sym2 Classical

namespace FixedChart
noncomputable section

section

variable {T : PeriodicTriangulation} {ω : T.V → Bool}

/-- The two faces of an occupied dual edge share a primal vertex
of each prescribed color. -/
private theorem wall_shared {t u : T.F}
    (he : s(t, u) ∈ T.occupiedDualEdges ω) (b : Bool) :
    ∃ i j : Fin 3, T.triVerts t i = T.triVerts u j ∧
      ω (T.triVerts t i) = b := by
  obtain ⟨d, hd, hne⟩ := he
  have h : ∃ i j : Fin 3,
      T.triVerts d.1 i = T.triVerts (T.oppSpoke d).1 j ∧
      ω (T.triVerts d.1 i) = b := by
    obtain ⟨h₁, h₂⟩ := BulkTransport.Dual.opposite T d
    have colors : ∀ x y c : Bool, x ≠ y → x = c ∨ y = c := by decide
    rcases colors _ _ b hne with hx | hy
    · exact ⟨d.2 + 1, (T.oppSpoke d).2 + 2, h₂.symm, hx⟩
    · exact ⟨d.2 + 2, (T.oppSpoke d).2 + 1, h₁.symm, hy⟩
  obtain ⟨i, j, hij, hi⟩ := h
  change s(d.1, (T.oppSpoke d).1) = s(t, u) at hd
  rcases Sym2.eq_iff.mp hd with ⟨ht, hu⟩ | ⟨hu, ht⟩
  · rw [← ht, ← hu]
    exact ⟨i, j, hij, hi⟩
  · rw [← ht, ← hu]
    exact ⟨j, i, hij.symm, (congrArg ω hij.symm).trans hi⟩

/-- Following both color banks confines all vertices of reachable
triangles to the union of the clusters of the starting triangle. -/
private theorem wall_finite_vertices (hf : FiniteClusters T ω) (a : T.F) :
    ∃ S : Set T.V, S.Finite ∧
      ∀ t : T.F, (SimpleGraph.fromEdgeSet (T.occupiedDualEdges ω)).Reachable a t →
        ∀ i : Fin 3, T.triVerts t i ∈ S := by
  let S : Set T.V := ⋃ v ∈ Set.range (T.triVerts a),
    {u | ∃ p : T.G.Walk v u, ∀ z ∈ p.support, ω z = ω v}
  have hS : S.Finite :=
    (Set.finite_range (T.triVerts a)).biUnion (fun v _ => hf v)
  have step {x y : T.V} (hx : x ∈ S) (hxy : T.G.Adj x y)
      (hc : ω x = ω y) : y ∈ S := by
    obtain ⟨v, hv, p, hp⟩ := Set.mem_iUnion₂.mp hx
    refine Set.mem_iUnion₂.mpr
      ⟨v, hv, p.append (Walk.cons hxy Walk.nil), ?_⟩
    intro z hz
    rw [Walk.mem_support_append_iff] at hz
    rcases hz with hz | hz
    · exact hp z hz
    · rw [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hp _ p.end_mem_support
      · exact hc.symm.trans (hp _ p.end_mem_support)
  refine ⟨S, hS, ?_⟩
  intro t ht
  have h := (SimpleGraph.reachable_iff_reflTransGen a t).mp ht
  clear ht
  induction h with
  | refl =>
    intro i
    refine Set.mem_iUnion₂.mpr
      ⟨T.triVerts a i, ⟨i, rfl⟩, Walk.nil, ?_⟩
    intro z hz
    rw [Walk.support_nil, List.mem_singleton] at hz
    exact congrArg ω hz
  | @tail u v _ hadj ih =>
    intro i
    have he : s(u, v) ∈ T.occupiedDualEdges ω :=
      ((SimpleGraph.fromEdgeSet_adj _).mp hadj).1
    obtain ⟨j, k, hjk, hj⟩ :=
      wall_shared (T := T) (ω := ω) he (ω (T.triVerts v i))
    have hk := ih j
    rw [hjk] at hk hj
    by_cases hki : k = i
    · subst k
      exact hk
    · exact step hk (T.tri_adj v k i hki) hj

/-- An ordered pair of primal endpoints determines its spoke uniquely.
Thus the finite union of clusters bounds the occupied component. -/
private theorem wall_finite_edges (hf : FiniteClusters T ω) (a : T.F) :
    {e ∈ T.occupiedDualEdges ω | ∀ t ∈ e,
      (SimpleGraph.fromEdgeSet (T.occupiedDualEdges ω)).Reachable a t}.Finite := by
  obtain ⟨S, hS, hvertices⟩ := wall_finite_vertices hf a
  let side (d : T.F × Fin 3) : T.V × T.V :=
    (T.triVerts d.1 (d.2 + 1), T.triVerts d.1 (d.2 + 2))
  have hside : Function.Injective side := by
    intro d f h
    have ha := T.tri_adj d.1 (d.2 + 2) (d.2 + 1)
      (PeriodicTriangulation.fin3_add2_ne_add1 d.2)
    obtain ⟨_, _, huniq⟩ := T.edge_two_faces ha.symm
    have h₁ := congrArg Prod.fst h.symm
    have h₂ := congrArg Prod.snd h.symm
    exact (huniq d ⟨rfl, rfl⟩).trans (huniq f ⟨h₁, h₂⟩).symm
  letI : Nonempty (T.F × Fin 3) := ⟨(a, 0)⟩
  refine ((hS.prod hS).image
    (fun p => T.dualEdgeOfSpoke (Function.invFun side p))).subset ?_
  rintro e ⟨he, hr⟩
  obtain ⟨d, rfl, _⟩ := he
  have hm := hvertices d.1 (hr d.1 (Sym2.mem_mk_left _ _))
  exact ⟨side d, ⟨hm (d.2 + 1), hm (d.2 + 2)⟩,
    congrArg T.dualEdgeOfSpoke (Function.leftInverse_invFun hside d)⟩

/-- A two-colored triangle has zero or two sides with unlike endpoints. -/
private theorem wall_degree (f : Fin 3 → Bool) :
    (Finset.univ.filter (fun j : Fin 3 => f (j + 1) ≠ f (j + 2))).card = 0 ∨
    (Finset.univ.filter (fun j : Fin 3 => f (j + 1) ≠ f (j + 2))).card = 2 := by
  have h (a b c : Bool) :
      let n : ℕ := (if b ≠ c then 1 else 0) + (if c ≠ a then 1 else 0) +
        (if a ≠ b then 1 else 0)
      n = 0 ∨ n = 2 := by
    cases a <;> cases b <;> cases c <;> decide
  rw [Finset.card_filter, Fin.sum_univ_three]
  exact h (f 0) (f 1) (f 2)

end

/-- Every occupied dual edge belongs to a finite simple occupied circuit
whenever every monochromatic primal cluster is finite. -/
theorem finite_walls {T : PeriodicTriangulation} {ω : T.V → Bool}
    (hf : FiniteClusters T ω) : FiniteWalls T ω := by
  intro e he
  obtain ⟨⟨a, i⟩, rfl, hcol⟩ := he
  let G := SimpleGraph.fromEdgeSet (T.occupiedDualEdges ω)
  have hfin := wall_finite_edges hf a
  let L := hfin.toFinset
  have memL (e : Sym2 T.F) :
      e ∈ L ↔ e ∈ T.occupiedDualEdges ω ∧ ∀ t ∈ e, G.Reachable a t :=
    hfin.mem_toFinset
  have addEdge {x y : T.F} (hx : G.Reachable a x) (hxy : G.Adj x y) :
      s(x, y) ∈ L := by
    refine (memL _).mpr ⟨hxy.1, ?_⟩
    intro t ht
    rcases Sym2.mem_iff.mp ht with h | h
    · rw [h]
      exact hx
    · rw [h]
      exact hx.trans hxy.reachable
  have memSpoke (t : T.F) (j : Fin 3) :
      T.dualEdgeOfSpoke (t, j) ∈ L ↔
        T.dualEdgeOfSpoke (t, j) ∈ T.occupiedDualEdges ω ∧ G.Reachable a t := by
    constructor
    · intro hj
      obtain ⟨ho, hr⟩ := (memL _).mp hj
      exact ⟨ho, hr t (Sym2.mem_mk_left _ _)⟩
    · rintro ⟨ho, ht⟩
      have ha : T.dualGraph.Adj t (T.oppSpoke (t, j)).1 := ⟨j, rfl⟩
      have hadj : G.Adj t (T.oppSpoke (t, j)).1 := ⟨ho, ha.ne⟩
      exact addEdge ht hadj
  let H := SimpleGraph.fromEdgeSet (L : Set (Sym2 T.F))
  have liftReach {t : T.F} (ht : G.Reachable a t) : H.Reachable a t := by
    have h := (SimpleGraph.reachable_iff_reflTransGen a t).mp ht
    clear ht
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail u v hau huv ih =>
      have hu : G.Reachable a u :=
        (SimpleGraph.reachable_iff_reflTransGen a u).mpr hau
      have hadj : H.Adj u v := ⟨addEdge hu huv, huv.2⟩
      exact ih.trans hadj.reachable
  have hi : T.dualEdgeOfSpoke (a, i) ∈ L :=
    (memSpoke a i).mpr ⟨⟨(a, i), rfl, hcol⟩, SimpleGraph.Reachable.refl _⟩
  have hsub : ∀ e' ∈ L, e' ∈ T.occupiedDualEdges ω :=
    fun e' he' => ((memL e').mp he').1
  refine ⟨L, ⟨⟨_, hi⟩, ?_, ?_, ?_⟩, hsub, hi⟩
  · intro e' he'
    obtain ⟨d, hd, _⟩ := hsub e' he'
    exact ⟨d, hd⟩
  · intro t
    by_cases ht : G.Reachable a t
    · have hfilter :
          (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (t, j) ∈ L)) =
          (Finset.univ.filter (fun j : Fin 3 =>
            ω (T.triVerts t (j + 1)) ≠ ω (T.triVerts t (j + 2)))) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, memSpoke,
          ht, and_true, BulkTransport.Dual.occupied_iff]
      rw [hfilter]
      exact wall_degree (ω ∘ T.triVerts t)
    · left
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj
      exact ht ((memSpoke t j).mp hj).2
  · rintro t u ⟨j, hj⟩ ⟨k, hk⟩
    have ht := liftReach ((memSpoke t j).mp hj).2
    have hu := liftReach ((memSpoke u k).mp hk).2
    exact ht.symm.trans hu

end
end FixedChart
