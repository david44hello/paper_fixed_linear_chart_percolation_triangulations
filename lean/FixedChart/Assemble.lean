-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Divide

@[expose] public section

/-! # From a single cone, polygonal separation and vertex splitting to the full estimates
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open Block Chain
open scoped Sym2
variable {T : PeriodicTriangulation} {p : Patch T}

theorem proper_piece (M : Polygon p) {P : List T.V} (g : Excursion M.B.D P)
    (hg : Deep g) : Proper M g.w := by
  refine ⟨g.path,g.different,g.start,g.finish,g.interior,?_,?_⟩
  · intro u v h
    have he := step_adjacency g.w h
    rcases g.step_inside hg h with hl|hr
    · exact M.lifts u hl v he
    · rw [Sym2.eq_swap]
      exact M.lifts v hr u he.symm
  · obtain ⟨v,hv,hd⟩ := hg
    exact ⟨v,hv,M.B.D.inner _ (by linarith [p.size,p.edges,T.dMax_pos])⟩

variable (M : Polygon p)
abbrev Halves := ∀ P (g : Excursion M.B.D P), Deep g → Division M g.w

def sidesOf (H : Halves M) : Sides M.B := by
  intro P g hg
  let Z := H P g hg
  refine ⟨⟨Z.R,fun t ht j => M.vertices _ (Z.sub ht) _,Z.side,Z.outside⟩,
    Z.start,Z.len,Z.short,Z.first,Z.last,fun i hi => facet_side (Z.arc i hi)⟩

def diagramOf (H : Halves M) : Diagram M.B where
  edges := M.edges
  lifts := fun v u hv he => M.lifts v hv u he
  regions := sidesOf M H
  right := fun P g hg => {v | corner T (H P g hg).R v}
  included := fun P g hg _ hv => (H P g hg).included hv
  lateral := fun P g hg _ hi => (H P g hg).lateral g.different hi
  cross := fun P g hg _ hu hn _ he hm => (H P g hg).cross M.covered hu hn he hm

def cellsOf (H : Halves M) : DiskCells (diagramOf M H) where
  old := M.old
  contains := M.carries
  vertices := M.vertices
  sub := fun P g hg _ ht => (H P g hg).sub ht
  identity := by
    intro P g hg f
    let Z := H P g hg
    let I := (diagramOf M H).regions P g hg
    have hs : M.old.filter (fun t => t ∈ I.side.cells) = Z.R := by
      ext t
      rw [Finset.mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨Z.sub h,h⟩⟩
    change (∑ t ∈ M.old.filter (fun t => t ∈ I.side.cells), triangle f (T.triVerts t)) = _
    rw [hs]
    exact Z.contour f

theorem triangulate (cone : ConeExistence T) (cut : CrosscutTheorem T)
    (split : VertexSplitting T) : Triangulated T := by
  intro p hd
  obtain ⟨M⟩ := cone p hd
  let H : Halves M := fun _ g hg => Classical.choice (cut M g.w (proper_piece M g hg))
  refine ⟨M.B,diagramOf M H,cellsOf M H,?_⟩
  intro x hx y hy hne c
  obtain ⟨J⟩ := split M.B M.edges M.old M.vertices M.cone x hx y hy hne
  exact insert_of_table (cellsOf M H) J hx hy c

theorem complete_estimates (hc : VertexCovered T) (par : PlaneParity T)
    (hf : ∀ S, FaceTheorem S) (hcrit : ∀ S, RimCriterion S)
    (cone : ConeExistence T) (cut : CrosscutTheorem T) (split : VertexSplitting T)
    (rsw : AllScalesRSWStatement T) (bk : ReimerInequality T PeriodicTriangulation.halfParam)
    (eq : Collar.RectangleEquality T) (alt : Collar.AlternatingSimpleBound T)
    (hrim : ComponentRimsStatement T) (bessel : InfiniteVolumeBesselStatement T)
    (bulk : BulkTransportStatement T) (rig : RigidityStatement T) (sub : SubtractionStatement T)
    (charts : Charts T) : Maximal T ∧ MeanSquare T ∧ FixedLimit T :=
  from_triangles hc par hf hcrit (triangulate cone cut split) rsw bk eq alt hrim bessel
    bulk rig sub charts

end
end FixedChart
