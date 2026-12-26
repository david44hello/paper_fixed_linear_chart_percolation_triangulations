-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Meet
public import FixedChart.SameCore
public import FixedChart.PartitionCycle
public import FixedChart.Perimeter
public import FixedChart.Bridge

@[expose] public section

/-! # Oriented boundary intervals and the core of a facial path
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open _root_.FixedChart.Count
variable {T : PeriodicTriangulation} {p : Patch T}

theorem Frontier.at_mem (B : Frontier p) (n : ℕ) : B.atIndex n ∈ B.D.boundary :=
  (B.on _).mpr (List.getElem_mem _)

def sideEdge (T : PeriodicTriangulation) (S : Set T.F) (u v : T.V) : Prop :=
  ∀ t j, (T.triVerts t (j+2) = u ∧ T.triVerts t (j+1) = v ∨
          T.triVerts t (j+2) = v ∧ T.triVerts t (j+1) = u) →
    t ∈ S ∨ (T.oppSpoke (t,j)).1 ∈ S

variable {B : Frontier p} {P : List T.V} {g : Excursion B.D P}

/-- The right part of a disk cut by a simple directed path. Its
old boundary runs in positive order from the first to the last endpoint. -/
structure Sector (B : Frontier p) {P : List T.V} (g : Excursion B.D P) where
  side : RightSide g
  start : ℕ
  len : ℕ
  shortTurn : len < B.cycle.length
  first : B.atIndex start = g.a
  last : B.atIndex (start+len) = g.b
  outsideEdges : ∀ i < len, sideEdge T side.cells (B.atIndex (start+i)) (B.atIndex (start+i+1))

def Sector.atPos (I : Sector B g) (i : ℕ) := B.atIndex (I.start+i)

variable {D : FixedChart.Disk p} {γ : Excursion D P} {ω η : T.V → Bool} {c : Bool}
  {l : T.Label} {δ h : ℝ} {R : RightSide γ} {u v : T.V}

theorem core_agreement (hc : VertexCovered T) (par : PlaneParity T) (rims : ComponentRimsStatement T)
    (hr : T.IsRimOfLabel η c l P) (he : Exits p P) (hg : Deep γ)
    (H : Good D ω η δ h) (ha : AtEnd R γ.a u δ) (hb : AtEnd R γ.b v δ)
    (link : ConnectedToPiece R η c u)
    {w : T.G.Walk u v} (hs : Along R η c w) (hp : w.IsPath)
    (t : ↥p.w.support) (j : Fin 3) :
    UsesStep γ.w.support (T.triVerts t.val (j+2)) (T.triVerts t.val (j+1)) ↔
    UsesStep w.support (T.triVerts t.val (j+2)) (T.triVerts t.val (j+1)) := by
  obtain ⟨_,_,M,A,B',U,V,hg',hw,hA,hB,hU,hV⟩ := common_middle hc par rims hr he hg H ha hb link hs hp
  exact same_core_steps p γ.w w A U M B' V hg' hw hA hB hU hV t j

end
end FixedChart
