-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Parity

@[expose] public section

/-! # Right-side shortcuts and odd crossings
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open _root_.FixedChart.Count
open BulkTransport.Dual
variable {T : PeriodicTriangulation} {p : Patch T} {D : FixedChart.Disk p}
  {P : List T.V} {g : Excursion D P} {η : T.V → Bool} {c : Bool} {l : T.Label}

theorem traversed_swap {V : Type} {L : List V} {u v : V} :
    traversed L u v ↔ traversed L v u := or_comm

theorem side_supported (R : RightSide g) : supported T R.cells g.w.support := by
  intro t j h
  rcases h with h | h
  · exact Or.inl (R.boundary t j h).1
  right
  obtain ⟨h₁,h₂⟩ := opposite T (t,j)
  exact (R.boundary (T.oppSpoke (t,j)).1 (T.oppSpoke (t,j)).2
    (by rw [h₁,h₂]; exact h)).1

theorem supported_of_part (R : RightSide g) {L : List T.V}
    (h : ∀ u v, traversed L u v → traversed g.w.support u v) :
    supported T R.cells L :=
  fun t j ht => side_supported R t j (h _ _ ht)

theorem step_adjacency {V : Type} {G : SimpleGraph V} {x y : V}
    (w : G.Walk x y) {a b : V} (h : UsesStep w.support a b) : G.Adj a b := by
  induction w with
  | nil =>
    obtain ⟨l,r,he⟩ := h
    have := congrArg List.length he
    simp at this
    omega
  | @cons x z y e tail ih =>
    obtain ⟨l,r,he⟩ := h
    rw [SimpleGraph.Walk.support_cons] at he
    cases l with
    | nil =>
      have ht : tail.support = z :: tail.support.tail := by cases tail <;> rfl
      rw [ht] at he
      simp only [List.nil_append, List.cons.injEq] at he
      exact he.1 ▸ he.2.1 ▸ e
    | cons v L => exact ih ⟨L,r,(List.cons.inj he).2⟩

/-- Every step of the directed crosscut is a bridge in the monochromatic
right side. The comparison walk may have self-intersections or repeated
contacts with the boundary. -/
theorem right_bridge (hc : VertexCovered T) (par : PlaneParity T)
    (rims : ComponentRimsStatement T) (hr : T.IsRimOfLabel η c l P) (he : Exits p P)
    (R : RightSide g) {a b : T.V} (q w : T.G.Walk a b) (hp : q.IsPath)
    (hpart : ∀ u v, traversed q.support u v → traversed g.w.support u v)
    (hw : supported T R.cells w.support) (hcol : ∀ v ∈ w.support, η v = c)
    (hq : ∀ v ∈ q.support, η v = c) :
    ∀ u v, traversed q.support u v → traversed w.support u v := by
  have aux (u v) (h : UsesStep g.w.support u v) (ht : traversed q.support u v) :
      traversed w.support u v := by
    by_contra hn
    obtain ⟨⟨t,j⟩,⟨hy,hx⟩,_⟩ := T.edge_two_faces (step_adjacency g.w h).symm
    change T.triVerts t (j+2) = u at hx
    change T.triVerts t (j+1) = v at hy
    subst u v
    obtain ⟨z,hz,path,hwhite⟩ := facing_escapes rims hr he g (t := t) (j := j) h
    obtain ⟨x,hx,hmem⟩ := interception hc par R q w hp (supported_of_part R hpart)
      hw h ht hn hz path
    have hblack : η x = c := hmem.elim (hq x) (hcol x)
    exact (Bool.not_eq_self c).mp ((hwhite x hx).symm.trans hblack)
  intro u v ht
  rcases hpart u v ht with h | h
  · exact aux u v h ht
  · exact traversed_swap.mpr (aux v u h (traversed_swap.mp ht))

/-- A highlighted edge can only be missed by an alternative route if
that route meets every escaping path of the other color. -/
theorem escape_hits_return (hc : VertexCovered T) (par : PlaneParity T)
    (R : RightSide g) {a b : T.V} (q w : T.G.Walk a b) (hp : q.IsPath)
    (hpart : ∀ u v, traversed q.support u v → traversed g.w.support u v)
    (hw : supported T R.cells w.support) (hq : ∀ v ∈ q.support, η v = c)
    {t : T.F} {j : Fin 3}
    (he : UsesStep g.w.support (T.triVerts t (j+2)) (T.triVerts t (j+1)))
    (hused : traversed q.support (T.triVerts t (j+2)) (T.triVerts t (j+1)))
    (hfree : ¬ traversed w.support (T.triVerts t (j+2)) (T.triVerts t (j+1)))
    {z : T.V} (hzo : Outside D z) (path : T.G.Walk (T.triVerts t j) z)
    (hwhite : ∀ x ∈ path.support, η x = !c) :
    ∃ x ∈ path.support, x ∈ w.support := by
  obtain ⟨x,hx,hmem⟩ := interception hc par R q w hp (supported_of_part R hpart)
    hw he hused hfree hzo path
  refine ⟨x,hx,hmem.resolve_left fun h => ?_⟩
  exact (Bool.not_eq_self c).mp ((hwhite x hx).symm.trans (hq x h))

end
end FixedChart
