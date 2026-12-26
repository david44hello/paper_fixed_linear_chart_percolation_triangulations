-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Count
public import FixedChart.Locality

@[expose] public section

/-! # The finite annular crossing graph for the packing estimate
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

/- The annulus 0.35 R to 0.91 R permits an opposite circuit at radii
0.40 R and 0.80 R. Both boundary strips have a full edge of slack. -/

namespace RingCount
open _root_.FixedChart.Count
variable {T : PeriodicTriangulation}

def ring (p : Patch T) : Finset T.V :=
  (T.ballVertsFinset p.x (91*p.R/100)).filter fun v => 35*p.R/100 ≤ ‖T.pos v - p.x‖

def inner (p : Patch T) : Set ↥(ring p) := {v | ‖T.pos v.val - p.x‖ ≤ 37*p.R/100}
def outer (p : Patch T) : Set ↥(ring p) := {v | 89*p.R/100 ≤ ‖T.pos v.val - p.x‖}

def graph (p : Patch T) (c : Bool) (ω : T.V → Bool) : SimpleGraph ↥(ring p) where
  Adj u v := T.G.Adj u.val v.val ∧ ω u.val = c ∧ ω v.val = c
  symm := by constructor; rintro u v ⟨h,a,b⟩; exact ⟨h.symm,b,a⟩
  loopless := by constructor; exact fun v h => T.G.loopless.irrefl v.val h.1

def packing (p : Patch T) (c : Bool) (ω : T.V → Bool) : ℕ :=
  maxDisjointPaths (graph p c ω) (inner p) (outer p)

def count (Δ : ℕ) (p : Patch T) (ω : T.V → Bool) : ℕ :=
  twoColorBound Δ (packing p true ω) (packing p false ω)

theorem radius_pos (p : Patch T) : 0 < p.R := by
  linarith [p.size,p.edges,T.dMax_pos]

theorem ring_mem (hc : VertexCovered T) (p : Patch T) (v : T.V) :
    v ∈ ring p ↔ 35*p.R/100 ≤ ‖T.pos v - p.x‖ ∧ ‖T.pos v - p.x‖ ≤ 91*p.R/100 := by
  rw [ring, Finset.mem_filter, and_comm]
  apply and_congr_right
  intro _
  constructor
  · intro hv
    unfold PeriodicTriangulation.ballVertsFinset at hv
    exact (Finset.mem_filter.mp hv).2
  · obtain ⟨t,j,hj⟩ := hc v
    exact T.mem_ballVertsFinset_of_triVert _ _ hj

theorem packing_eq (p : Patch T) (c : Bool) {ω ξ : T.V → Bool}
    (h : ∀ v ∈ ring p, ω v = ξ v) : packing p c ω = packing p c ξ := by
  have hg : graph p c ω = graph p c ξ := by
    ext u v
    change (T.G.Adj u.val v.val ∧ ω u.val = c ∧ ω v.val = c) ↔ _
    rw [h u.val u.property, h v.val v.property]
    rfl
  rw [packing, packing, hg]

end RingCount

end
end FixedChart
