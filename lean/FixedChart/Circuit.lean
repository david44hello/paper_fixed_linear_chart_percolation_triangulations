-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Block

@[expose] public section

/-! # Vertex-deletion connectivity of a simple cycle
Version 1.
-/

set_option autoImplicit false

open SimpleGraph PercolationRSW

namespace FixedChart
noncomputable section
namespace Block

/-- A simple cycle remains connected after deleting any one vertex. -/
theorem Cycle.strong {V : Type} {G : SimpleGraph V} {h : V} (Q : Cycle G h) :
    Strong G Q.points := by
  classical
  intro z x y hx hy hxz hyz
  suffices reach : ∃ c : V, ∀ u ∈ Q.points, u ≠ z →
      ∃ p : G.Walk c u, ∀ t ∈ p.support, t ∈ Q.points ∧ t ≠ z by
    obtain ⟨c, hc⟩ := reach
    obtain ⟨p, hp⟩ := hc x hx hxz
    obtain ⟨q, hq⟩ := hc y hy hyz
    refine ⟨p.reverse.append q, ?_⟩
    intro t ht
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at ht
    exact ht.elim (hp t) (hq t)
  by_cases hhz : h = z
  · -- Deleting the distinguished vertex leaves the entire simple path.
    subst z
    refine ⟨Q.a, ?_⟩
    intro u hu hne
    change u = h ∨ u ∈ Q.path.support at hu
    have hmem := hu.resolve_left hne
    refine ⟨Q.path.takeUntil u hmem, ?_⟩
    intro t ht
    have hm : t ∈ Q.path.support :=
      Walk.support_takeUntil_subset_support _ _ ht
    refine ⟨Or.inr hm, ?_⟩
    intro he
    subst t
    exact Q.avoids hm
  · -- From the distinguished vertex, one of the two arms avoids z.
    refine ⟨h, ?_⟩
    intro u hu hne
    change u = h ∨ u ∈ Q.path.support at hu
    rcases hu with hu | hu
    · subst u
      refine ⟨Walk.nil, ?_⟩
      intro t ht
      rw [Walk.support_nil, List.mem_singleton] at ht
      subst t
      exact ⟨Or.inl rfl, hhz⟩
    · have viaEdge {v : V} (e : G.Adj h v) (p : G.Walk v u)
          (hp : p.support ⊆ Q.path.support) (hz : z ∉ p.support) :
          ∃ w : G.Walk h u, ∀ t ∈ w.support, t ∈ Q.points ∧ t ≠ z := by
        refine ⟨Walk.cons e p, ?_⟩
        intro t ht
        rw [Walk.support_cons, List.mem_cons] at ht
        rcases ht with ht | ht
        · subst t
          exact ⟨Or.inl rfl, hhz⟩
        · refine ⟨Or.inr (hp ht), ?_⟩
          intro he
          subst t
          exact hz ht
      obtain ⟨_, _, hp, hq, hmeet⟩ := split_path Q.simple hu
      by_cases hz : z ∈ (Q.path.takeUntil u hu).support
      · exact viaEdge Q.back.symm (Q.path.dropUntil u hu).reverse hq
          (fun hz' => hne (hmeet z hz hz').symm)
      · exact viaEdge Q.out (Q.path.takeUntil u hu) hp hz

/-- The distinguished vertex and its two neighbors are distinct. -/
theorem Cycle.three {S : FiniteSphericalTriangulation} {h : S.V}
    (Q : Cycle S.G h) : atLeastThree S Q.points := by
  exact ⟨h, Or.inl rfl,
    Q.a, Or.inr Q.path.start_mem_support,
    Q.b, Or.inr Q.path.end_mem_support,
    Q.out.ne, Q.back.symm.ne, Q.different⟩

/-- Both endpoints of every directed step belong to the cycle. -/
theorem Cycle.ends {V : Type} {G : SimpleGraph V} {h u v : V}
    (Q : Cycle G h) (hs : Q.step u v) : u ∈ Q.points ∧ v ∈ Q.points := by
  rcases hs with ⟨hu, hv⟩ | ⟨hu, hv⟩ | hs
  · subst u v
    exact ⟨Or.inl rfl, Or.inr Q.path.start_mem_support⟩
  · subst u v
    exact ⟨Or.inr Q.path.end_mem_support, Or.inl rfl⟩
  · obtain ⟨hu, hv⟩ := step_mem hs
    exact ⟨Or.inr hu, Or.inr hv⟩

end Block
end
end FixedChart
