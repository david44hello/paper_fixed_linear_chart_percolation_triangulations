-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Escape

@[expose] public section

/-! # Separation at a directed boundary edge by planar cut parity
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open SimpleGraph
open _root_.FixedChart.Count
variable {T : PeriodicTriangulation} {p : Patch T} {D : FixedChart.Disk p}
  {P : List T.V} {g : Excursion D P}

def traversed {V : Type} (w : List V) (u v : V) : Prop :=
  UsesStep w u v ∨ UsesStep w v u

/-- The mod-two boundary property of a plane graph. The closed walk made
of a simple path and a return walk colors the triangles by winding parity.
Across a side used once the color changes. Across an unused side it does
not. A vertex off the trace has the color of all its incident triangles. -/
def PlaneParity (T : PeriodicTriangulation) : Prop :=
  ∀ {a b : T.V} (q w : T.G.Walk a b), q.IsPath →
    ∃ (F : T.F → Bool) (V : T.V → Bool),
      (∀ t j, let u := T.triVerts t (j+2)
              let v := T.triVerts t (j+1)
              ¬ traversed w.support u v →
                (F t ≠ F (T.oppSpoke (t,j)).1 ↔ traversed q.support u v)) ∧
      ∀ z, z ∉ q.support → z ∉ w.support →
        ∀ t j, T.triVerts t j = z → F t = V z

/-- Closed edges of a union of triangles, recorded by their two incident
faces. -/
def supported (T : PeriodicTriangulation) (U : Set T.F) (L : List T.V) : Prop :=
  ∀ t j, traversed L (T.triVerts t (j+2)) (T.triVerts t (j+1)) →
    t ∈ U ∨ (T.oppSpoke (t,j)).1 ∈ U

/-- The part of a disk to the right of a directed crosscut. We only
need its side along the crosscut, containment in the original disk,
and dual connectivity of its exterior. -/
structure RightSide (g : Excursion D P) where
  cells : Set T.F
  contained : ∀ t ∈ cells, ∀ j, T.triVerts t j ∈ D.inside ∪ D.boundary
  boundary : ∀ t j, UsesStep g.w.support (T.triVerts t (j+2)) (T.triVerts t (j+1)) →
    t ∈ cells ∧ (T.oppSpoke (t,j)).1 ∉ cells
  outside : (T.dualGraph.induce cellsᶜ).Preconnected

/-- Colors with zero jumps along an exterior dual walk are constant
between its endpoints. -/
theorem reachable_constant {V : Type} {G : SimpleGraph V} {α : Type}
    (f : V → α) (h : ∀ a b, G.Adj a b → f a = f b)
    {x y : V} (hr : G.Reachable x y) : f x = f y := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | cons e _ ih => exact (h _ _ e).trans ih

private theorem across_avoid {a b : T.V} {q w : T.G.Walk a b} {F : T.F → Bool}
    {V : T.V → Bool}
    (hf : ∀ z, z ∉ q.support → z ∉ w.support → ∀ t j, T.triVerts t j = z → F t = V z)
    {u v : T.V} (path : T.G.Walk u v)
    (ha : ∀ z ∈ path.support, z ∉ q.support ∧ z ∉ w.support) : V u = V v := by
  induction path with
  | nil => rfl
  | @cons u z v e rest ih =>
    obtain ⟨⟨t,j⟩,⟨hu,hz⟩,_⟩ := T.edge_two_faces e
    have hu' := ha u (by simp)
    have hz' := ha z (by simp)
    have he : V u = V z := (hf u hu'.1 hu'.2 t (j+1) hu).symm.trans (hf z hz'.1 hz'.2 t (j+2) hz)
    exact he.trans (ih (fun z hz => ha z (List.mem_cons_of_mem _ hz)))

/-- If a closed walk inside the right disk uses a crosscut edge once,
a path from the facing vertex to the strict exterior hits the walk.
The return walk need not be simple. -/
theorem interception (hc : VertexCovered T) (hpar : PlaneParity T) (R : RightSide g)
    {a b : T.V} (q w : T.G.Walk a b) (hq : q.IsPath)
    (hqR : supported T R.cells q.support) (hwR : supported T R.cells w.support)
    {t : T.F} {j : Fin 3}
    (he : UsesStep g.w.support (T.triVerts t (j+2)) (T.triVerts t (j+1)))
    (hused : traversed q.support (T.triVerts t (j+2)) (T.triVerts t (j+1)))
    (hfree : ¬ traversed w.support (T.triVerts t (j+2)) (T.triVerts t (j+1)))
    {z : T.V} (hzo : Outside D z) (path : T.G.Walk (T.triVerts t j) z) :
    ∃ v ∈ path.support, v ∈ q.support ∨ v ∈ w.support := by
  obtain ⟨F,V,hjump,hvertex⟩ := hpar q w hq
  obtain ⟨_,hext⟩ := R.boundary _ _ he
  obtain ⟨u,i,hu⟩ := hc z
  have hout : u ∉ R.cells := fun h => hzo (hu ▸ R.contained u h i)
  have heq : F (T.oppSpoke (t,j)).1 = F u := by
    refine reachable_constant (fun w : ↥(R.cellsᶜ) => F w.val) ?_
      (R.outside ⟨_,hext⟩ ⟨u,hout⟩)
    rintro ⟨y,hy⟩ ⟨v,hv⟩ ⟨k,hk⟩
    change (T.oppSpoke (y,k)).1 = v at hk
    change F y = F v
    subst v
    have hneg : ¬(y ∈ R.cells ∨ (T.oppSpoke (y,k)).1 ∈ R.cells) := not_or.mpr ⟨hy,hv⟩
    exact not_not.mp fun hne => hneg (hqR y k ((hjump y k
      (fun h => hneg (hwR y k h))).mp hne))
  by_contra! hn
  have havoid (v) (hv : v ∈ path.support) := hn v hv
  obtain ⟨hx,hx'⟩ := havoid _ path.start_mem_support
  obtain ⟨hz,hz'⟩ := havoid _ path.end_mem_support
  have hc' := across_avoid hvertex path havoid
  have ht : F t = F u := (hvertex _ hx hx' t j rfl).trans (hc'.trans (hvertex z hz hz' u i hu).symm)
  exact (hjump t j hfree).mpr hused (ht.trans heq.symm)

end
end FixedChart
