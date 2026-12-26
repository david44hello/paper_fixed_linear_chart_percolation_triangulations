-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Defs
public import FixedChart.Trace

@[expose] public section

/-! # Connectivity of the opposite bank of a rim
Version 1.
-/

set_option autoImplicit false

open PercolationRSW SimpleGraph
open scoped Sym2 Classical

namespace FixedChart
noncomputable section

section

variable {T : PeriodicTriangulation} {ω : T.V → Bool} {l : T.Label}

/-- The two triangles across an occupied spoke share a vertex
of each prescribed color. -/
private theorem bank_spoke (hl : T.IsActiveLabel ω l) {t : T.F} {k : Fin 3}
    (hk : T.dualEdgeOfSpoke (t, k) ∈ l.1) (b : Bool) :
    ∃ i j : Fin 3,
      T.triVerts t i = T.triVerts (T.oppSpoke (t, k)).1 j ∧
      ω (T.triVerts t i) = b := by
  have hne := (BulkTransport.Dual.occupied_iff T ω (t, k)).mp (hl.2.1 _ hk)
  obtain ⟨h₁, h₂⟩ := BulkTransport.Dual.opposite T (t, k)
  have colors : ∀ x y d : Bool, x ≠ y → x = d ∨ y = d := by decide
  rcases colors _ _ b hne with h | h
  · exact ⟨k + 1, (T.oppSpoke (t, k)).2 + 2, h₂.symm, h⟩
  · exact ⟨k + 2, (T.oppSpoke (t, k)).2 + 1, h₁.symm, h⟩

/-- A monochromatic walk starting at one vertex of a triangle
can start at any other vertex of the same color in that triangle. -/
private theorem bank_extend (t : T.F) (i : Fin 3) {x : T.V} {b : Bool}
    (p : T.G.Walk (T.triVerts t i) x) (hp : ∀ z ∈ p.support, ω z = b) :
    ∀ j : Fin 3, ω (T.triVerts t j) = b →
      ∃ w : T.G.Walk (T.triVerts t j) x, ∀ z ∈ w.support, ω z = b := by
  intro j hj
  by_cases h : j = i
  · subst j
    exact ⟨p, hp⟩
  refine ⟨Walk.cons (T.tri_adj t j i h) p, ?_⟩
  intro z hz
  rw [Walk.support_cons, List.mem_cons] at hz
  rcases hz with rfl | hz
  · exact hj
  · exact hp z hz

/-- Along a connected occupied wall, all vertices of a given color
in its incident triangles belong to a single cluster. -/
private theorem bank_walk (hl : T.IsActiveLabel ω l) {t u : T.F}
    (ht : T.vertexOnDualSet l.1 t) (hu : T.vertexOnDualSet l.1 u)
    {b : Bool} {i : Fin 3} (hi : ω (T.triVerts t i) = b) :
    ∀ j : Fin 3, ω (T.triVerts u j) = b →
      ∃ w : T.G.Walk (T.triVerts u j) (T.triVerts t i),
        ∀ z ∈ w.support, ω z = b := by
  have h := (SimpleGraph.reachable_iff_reflTransGen t u).mp
    (hl.1.2.2.2 t u ht hu)
  clear hu
  induction h with
  | refl =>
    refine bank_extend (T := T) (ω := ω) (b := b) t i Walk.nil ?_
    intro z hz
    rw [Walk.support_nil, List.mem_singleton] at hz
    subst z
    exact hi
  | @tail v w _ hadj ih =>
    have he : s(v, w) ∈ l.1 := ((SimpleGraph.fromEdgeSet_adj _).mp hadj).1
    obtain ⟨k, hk⟩ := BulkTransport.Dual.incident hl he
    have hw : (T.oppSpoke (v, k)).1 = w := by
      change s(v, (T.oppSpoke (v, k)).1) = s(v, w) at hk
      rcases Sym2.eq_iff.mp hk with h | h
      · exact h.2
      · exact h.2.trans h.1
    have hm : T.dualEdgeOfSpoke (v, k) ∈ l.1 := by
      rw [hk]
      exact he
    obtain ⟨a, d, had, ha⟩ := bank_spoke hl hm b
    have hpath := ih a ha
    rw [hw] at had
    rw [had] at hpath
    obtain ⟨p, hp⟩ := hpath
    exact bank_extend (T := T) (ω := ω) w d p hp

/-- The right-hand triangle of a directed rim edge lies on the wall.
Its opposite-colored vertex must be the third vertex. -/
private theorem bank_facing {c : Bool} {P : List T.V}
    (hr : T.IsRimOfLabel ω c l P) (t : T.F) (j : Fin 3)
    (he : RingCount.OnEdge (T := T) P
      (T.triVerts t (j + 2)) (T.triVerts t (j + 1))) :
    T.vertexOnDualSet l.1 t ∧ ω (T.triVerts t j) = !c := by
  have ht : T.vertexOnDualSet l.1 t := ((plane_edge hr t j).mpr he).1
  refine ⟨ht, ?_⟩
  obtain ⟨k, hk⟩ := ht
  obtain ⟨a, _, _, ha⟩ := bank_spoke hr.1 hk (!c)
  have haj : a = j := by
    by_contra hne
    have other : ∀ x y : Fin 3, x ≠ y → x = y + 1 ∨ x = y + 2 := by decide
    obtain ⟨i, hx, hy⟩ := he
    apply (show (!c) ≠ c by cases c <;> decide)
    refine ha.symm.trans (hr.2.2.1 _ ?_)
    rcases other a j hne with h | h
    · rw [h, ← hy]
      exact List.getElem_mem _
    · rw [h, ← hx]
      exact List.getElem_mem _
  subst a
  exact ha

end

/-- The third vertices facing any two directed edges of a rim
are joined by a walk of the opposite color along the wall. -/
theorem facing_bank {T : PeriodicTriangulation} {ω : T.V → Bool} {c : Bool}
    {l : T.Label} {P : List T.V} (hr : T.IsRimOfLabel ω c l P) :
    ∀ (i₁ i₂ : Fin P.length) (t₁ t₂ : T.F) (j₁ j₂ : Fin 3),
      T.triVerts t₁ (j₁ + 2) = P[i₁.val] →
      T.triVerts t₁ (j₁ + 1) = P[(i₁.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i₁.isLt)) →
      T.triVerts t₂ (j₂ + 2) = P[i₂.val] →
      T.triVerts t₂ (j₂ + 1) = P[(i₂.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i₂.isLt)) →
      ∃ w : T.G.Walk (T.triVerts t₁ j₁) (T.triVerts t₂ j₂),
        ∀ z ∈ w.support, ω z = !c := by
  intro i₁ i₂ t₁ t₂ j₁ j₂ hx₁ hy₁ hx₂ hy₂
  obtain ⟨ht₁, hc₁⟩ := bank_facing hr t₁ j₁ ⟨i₁, hx₁.symm, hy₁.symm⟩
  obtain ⟨ht₂, hc₂⟩ := bank_facing hr t₂ j₂ ⟨i₂, hx₂.symm, hy₂.symm⟩
  exact bank_walk hr.1 ht₂ ht₁ hc₂ j₁ hc₁

end
end FixedChart
