-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Spine

@[expose] public section

/-! # Determining the orientations from a single interior edge
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Winding
open Chain _root_.FixedChart.Count SimpleGraph
variable {T : PeriodicTriangulation} {p : Patch T} {a b : T.V}
  {M : Polygon p} {q : T.G.Walk a b}

/-- The two indices sum to the indicator of the old disk. -/
theorem total_index (A : Arcs M.B a b) (q : T.G.Walk a b) (D : Index T)
    (hc : ∀ f, current A.right A.left f = ∑ t ∈ M.old, triangle f (T.triVerts t)) (t : T.F) :
    current q A.left (D.ray t) + current A.right q (D.ray t) =
      if t ∈ M.old then 1 else 0 := by
  simpa [current,D.unit] using (show
      current q A.left (D.ray t) + current A.right q (D.ray t) =
        ∑ u ∈ M.old, triangle (D.ray t) (T.triVerts u) from
    (show current q A.left (D.ray t) + current A.right q (D.ray t) =
      current A.right A.left (D.ray t) by unfold current; abel).trans (hc _))

def Jump (D : Index T) (l r : T.G.Walk a b) :=
  ∀ t j, UsesStep l.support (T.triVerts t (j+2)) (T.triVerts t (j+1)) →
    current l r (D.ray t) - current l r (D.ray (T.oppSpoke (t,j)).1) = 1

/-- Fixing both signs here avoids presupposing which domain is on
the right of the excursion. -/
theorem signs (h : Proper M q) (A : Arcs M.B a b) (D : Index T)
    (hc : ∀ f, current A.right A.left f = ∑ t ∈ M.old, triangle f (T.triVerts t))
    (hj : Jump D q A.left)
    {R L : Finset T.F} {d e : ℤ}
    (hr : ∀ t, current q A.left (D.ray t) = if t ∈ R then d else 0)
    (hl : ∀ t, current A.right q (D.ray t) = if t ∈ L then e else 0) :
    d = 1 ∧ e = 1 := by
  obtain ⟨t,j,hs,ha,hb⟩ := link_at_cut h A D hc
  let u := (T.oppSpoke (t,j)).1
  have sum (v : T.F) :
      current q A.left (D.ray v) + current A.right q (D.ray v) =
      current A.right A.left (D.ray v) := by unfold current; abel
  have ht := (sum t).trans ha
  have hu := (sum u).trans hb
  have hstep : current q A.left (D.ray t) - current q A.left (D.ray u) = 1 := hj t j hs
  rw [hr,hl] at ht hu
  rw [hr,hr] at hstep
  split_ifs at ht hu hstep <;> omega

theorem partition (A : Arcs M.B a b) (q : T.G.Walk a b) (D : Index T)
    (hc : ∀ f, current A.right A.left f = ∑ t ∈ M.old, triangle f (T.triVerts t))
    {R L : Finset T.F}
    (hr : ∀ t, current q A.left (D.ray t) = if t ∈ R then 1 else 0)
    (hl : ∀ t, current A.right q (D.ray t) = if t ∈ L then 1 else 0) :
    M.old = R ∪ L ∧ (∀ z, corner T R z → corner T L z → z ∈ q.support) := by
  have total (t : T.F) := total_index A q D hc t
  have hd (t : T.F) (ht : current q A.left (D.ray t) = 1)
      (ht' : current A.right q (D.ray t) = 1) : False := by
    have hsum := total t
    rw [ht,ht'] at hsum
    split at hsum <;> omega
  constructor
  · ext t
    have hsum := total t
    rw [hr,hl] at hsum
    rw [Finset.mem_union]
    split_ifs at hsum <;> first | omega | tauto
  · rintro z ⟨t,ht,i,hi⟩ ⟨u,hu,j,hj⟩
    by_contra hz
    have ht' := (hr t).trans (ite_eq_left ht)
    have hu' := (hl u).trans (ite_eq_left hu)
    by_cases hL : z ∈ A.left.support
    · have hR : z ∉ A.right.support := by
        intro hR
        rcases A.meet z hL hR with rfl | rfl
        · exact hz q.start_mem_support
        · exact hz q.end_mem_support
      exact hd t ht' ((D.away A.right q z hR hz t i u j hi hj).trans hu')
    · exact hd u ((D.away q A.left z hz hL u j t i hj hi).trans ht') hu'

end Winding
end
end FixedChart
