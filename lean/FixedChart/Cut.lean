-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Degree
public import FixedChart.Failures

@[expose] public section

/-! # A boundary disk and directed cut excursions
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open RingCount _root_.FixedChart.Count
variable {T : PeriodicTriangulation}

variable {p : Patch T}

/-- Follow the orientation of the rim. The two endpoints are the only
boundary visits, and all remaining vertices are strictly inside. -/
structure Excursion (D : Disk p) (P : List T.V) where
  a : T.V
  b : T.V
  w : T.G.Walk a b
  path : w.IsPath
  start : a ∈ D.boundary
  finish : b ∈ D.boundary
  different : a ≠ b
  interior : ∀ u ∈ w.support, u ≠ a → u ≠ b → u ∈ D.inside
  follows : ∀ u v, UsesStep w.support u v → OnEdge (T := T) P u v

/-- Sufficient to visit a supported directed edge. -/
def Deep {D : Disk p} {P : List T.V} (g : Excursion D P) : Prop :=
  ∃ v ∈ g.w.support, ‖T.pos v - p.x‖ ≤ p.R/3

def Exits (p : Patch T) (P : List T.V) : Prop := ∃ v ∈ P, 2*p.R < ‖T.pos v - p.x‖

theorem Disk.far (D : Disk p) {v : T.V} (hv : v ∈ D.boundary) :
    p.R - 2*p.d ≤ ‖T.pos v - p.x‖ :=
  le_of_not_gt fun h => Set.disjoint_left.mp D.disjoint (D.inner v h) hv

theorem Disk.beyond (D : Disk p) {v : T.V} (hv : v ∈ D.boundary) :
    91*p.R/100 < ‖T.pos v - p.x‖ := by linarith [D.far hv,p.size,p.edges,T.dMax_pos]

theorem Disk.exit (D : Disk p) {v : T.V} (hv : 2*p.R < ‖T.pos v - p.x‖) :
    v ∉ D.inside ∪ D.boundary := by
  intro h
  linarith [D.outer v h,p.size,p.edges,T.dMax_pos]

end
end FixedChart
