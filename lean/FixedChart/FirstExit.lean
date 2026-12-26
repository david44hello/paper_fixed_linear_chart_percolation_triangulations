-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Escape

@[expose] public section

/-! # First exits of opposite-color walks and containment of facing vertices
Version 1. -/

set_option autoImplicit false

open PercolationRSW SimpleGraph
open scoped Classical

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation} {p : Patch T} {D : FixedChart.Disk p}
  {η : T.V → Bool} {c : Bool} {P : List T.V}

/-- Stop a walk at its first exterior vertex, retaining only vertices
of the original walk. -/
private theorem exit_prefix {a b : T.V} (q : T.G.Walk a b)
    (ha : a ∈ D.inside ∪ D.boundary) (hb : Outside D b) :
    ∃ (z : T.V) (w : T.G.Walk a z), Outside D z ∧
      ∀ t ∈ w.support, t ∈ q.support ∧
        (t ≠ z → t ∈ D.inside ∪ D.boundary) := by
  revert ha hb
  induction q with
  | nil =>
    intro ha hb
    exact (hb ha).elim
  | @cons x y b e q ih =>
    intro hx hb
    have htail : ∃ (z : T.V) (w : T.G.Walk y z), Outside D z ∧
        ∀ t ∈ w.support, t ∈ q.support ∧
          (t ≠ z → t ∈ D.inside ∪ D.boundary) := by
      by_cases hy : y ∈ D.inside ∪ D.boundary
      · exact ih hy hb
      · refine ⟨y, Walk.nil, hy, ?_⟩
        intro t ht
        simp only [Walk.support_nil, List.mem_singleton] at ht
        subst t
        exact ⟨Walk.start_mem_support q, fun h => (h rfl).elim⟩
    obtain ⟨z, w, hz, hw⟩ := htail
    refine ⟨z, Walk.cons e w, hz, ?_⟩
    intro t ht
    rw [Walk.support_cons, List.mem_cons] at ht
    rcases ht with ht | ht
    · subst t
      exact ⟨Walk.start_mem_support (Walk.cons e q), fun _ => hx⟩
    · exact ⟨List.mem_cons_of_mem x (hw t ht).1, (hw t ht).2⟩

/-- An opposite-color escape admits a simple path whose only exterior
vertex is its endpoint. -/
theorem first_exit {start : T.V}
    (hstart : start ∈ D.inside ∪ D.boundary)
    (he : Escapes D η c start) :
    ∃ (z : T.V) (w : T.G.Walk start z), Outside D z ∧ w.IsPath ∧
      (∀ t ∈ w.support, η t = !c) ∧
      (∀ t ∈ w.support, t ≠ z → t ∈ D.inside ∪ D.boundary) := by
  obtain ⟨b, hb, q, hq⟩ := he
  obtain ⟨z, w, hz, hw⟩ := exit_prefix q hstart hb
  refine ⟨z, w.bypass, hz, w.bypass_isPath, ?_, ?_⟩
  · intro t ht
    exact hq t (hw t (w.support_bypass_subset_support ht)).1
  · intro t ht
    exact (hw t (w.support_bypass_subset_support ht)).2

/-- Reverse the prefix ending at a boundary visit. Simplicity ensures
that the exterior endpoint does not occur on this prefix. -/
theorem boundary_to_start {start z u : T.V} (w : T.G.Walk start z)
    (hz : Outside D z) (hp : w.IsPath)
    (hcol : ∀ t ∈ w.support, η t = !c)
    (hin : ∀ t ∈ w.support, t ≠ z → t ∈ D.inside ∪ D.boundary)
    (hu : u ∈ w.support) (hb : u ∈ D.boundary) :
    ∃ v : T.G.Walk u start,
      (∀ t ∈ v.support, t ∈ D.inside ∪ D.boundary) ∧
      (∀ t ∈ v.support, η t = !c) := by
  have hzu : z ≠ u := by
    intro h
    apply hz
    rw [h]
    exact Or.inr hb
  have havoid : z ∉ (w.takeUntil u hu).support :=
    Walk.endpoint_notMem_support_takeUntil hp hu hzu
  refine ⟨(w.takeUntil u hu).reverse, ?_, ?_⟩
  · intro t ht
    rw [Walk.support_reverse, List.mem_reverse] at ht
    have hne : t ≠ z := by
      intro h
      subst t
      exact havoid ht
    exact hin t (Walk.support_takeUntil_subset_support _ _ ht) hne
  · intro t ht
    rw [Walk.support_reverse, List.mem_reverse] at ht
    exact hcol t (Walk.support_takeUntil_subset_support _ _ ht)

/-- Every step of a deep piece has an interior endpoint. Consecutive
steps share an interior vertex, so the property propagates from a
step leaving a core vertex to every step of the piece. -/
theorem Excursion.step_inside (g : Excursion D P) (hg : Deep g)
    {x y : T.V} (hs : Count.UsesStep g.w.support x y) :
    x ∈ D.inside ∨ y ∈ D.inside := by
  obtain ⟨v, hv, hnear⟩ := hg
  have hvi : v ∈ D.inside :=
    D.inner v (by linarith only [hnear, p.size, p.edges, T.dMax_pos])
  have hvb : v ≠ g.b := by
    intro h
    rw [h] at hvi
    exact Set.disjoint_left.mp D.disjoint hvi g.finish
  obtain ⟨u, _, hstep⟩ := Count.exists_outgoing_step g.w hv hvb
  have hprop (i j k : T.V)
      (hij : Count.UsesStep g.w.support i j)
      (hjk : Count.UsesStep g.w.support j k) :
      (i ∈ D.inside ∨ j ∈ D.inside) ↔
        (j ∈ D.inside ∨ k ∈ D.inside) := by
    have hrev : Count.UsesStep g.w.reverse.support k j := by
      rw [Walk.support_reverse]
      exact reverse_step hjk
    have hj : j ∈ D.inside :=
      g.interior j (step_mem hij).2 (step_not_start g.path hij)
        (step_not_start g.path.reverse hrev)
    exact ⟨fun _ => Or.inl hj, fun _ => Or.inr hj⟩
  exact (along_steps (fun i j => i ∈ D.inside ∨ j ∈ D.inside)
    g.w.support hprop v u x y hstep hs).mp (Or.inl hvi)

/-- The third vertex facing any directed step of a deep piece belongs
to the closed disk by adjacency to an interior endpoint. -/
theorem facing_contained (g : Excursion D P) (hg : Deep g)
    {t : T.F} {j : Fin 3}
    (hs : Count.UsesStep g.w.support
      (T.triVerts t (j + 2)) (T.triVerts t (j + 1))) :
    T.triVerts t j ∈ D.inside ∪ D.boundary := by
  rcases g.step_inside hg hs with hi | hi
  · exact D.separates _ hi _
      (T.tri_adj t (j + 2) j (by fin_cases j <;> decide))
  · exact D.separates _ hi _
      (T.tri_adj t (j + 1) j (by fin_cases j <;> decide))

end
end FixedChart
