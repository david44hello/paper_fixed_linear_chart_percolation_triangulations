-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Interior
public import FixedChart.Noncross
public import FixedChart.Stop
public import FixedChart.PathOrder
public import FixedChart.Reduction

@[expose] public section

/-! # From simple crossings in a finite rectangle to the collar estimate
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Collar
variable {T : PeriodicTriangulation}

/-- The finite clipped graph is drawn in the closed half-annulus.
Retained segments are interior. Each boundary stub has one endpoint
on its own semicircle and is interior before that contact. -/
theorem draw (hc : VertexCovered T) (n : ℂ) {r s : ℝ} (hr : 0 < r)
    (hs : r + 4*T.dMax < s) (hi : regular T r) :
    Nonempty (Drawing T n r s) := by
  obtain ⟨f⟩ := cuts_exist T n hr hs
  refine ⟨⟨f,?_,port_finite hc,edge_inside hi,stubs_disjoint hs f,
    stub_no_vertex hc f,stub_no_edge f,stub_positive f,foot_unique f⟩⟩
  intro v hv
  exact mem_keep hc (by linarith [hv.2.2,T.dMax_pos])

theorem finite_of_rectangle (hc : VertexCovered T) (eq : RectangleEquality T) :
    FiniteOrdered T := by
  intro n hn r s hr hs hi _ w
  obtain ⟨D⟩ := draw hc n hr hs hi
  rw [paths_eq D, paths_eq D]
  exact eq n hn r s hr (by linarith [T.dMax_pos]) D w

theorem tangent_of_simple (hc : VertexCovered T) (eq : RectangleEquality T)
    (alt : AlternatingSimpleBound T) : TangentBound T :=
  tangent_bound (ordered_of_finite hc (finite_of_rectangle hc eq)) (alternating_of_simple alt)

end Collar

/-- The crossing hypotheses refer to simple, disjoint paths and strict
order on the outer semicircle. The remaining single-visit statement is
the geometric reconstruction in Section 3. -/
theorem via_single_visit {T : PeriodicTriangulation} (hc : VertexCovered T)
    (rsw : AllScalesRSWStatement T) (bk : ReimerInequality T PeriodicTriangulation.halfParam)
    (eq : Collar.RectangleEquality T) (alt : Collar.AlternatingSimpleBound T)
    (hrim : ComponentRimsStatement T) (bessel : InfiniteVolumeBesselStatement T)
    (bulk : BulkTransportStatement T) (rig : RigidityStatement T) (sub : SubtractionStatement T)
    (charts : Charts T) (pieces : SinglePiece T) :
    Maximal T ∧ MeanSquare T ∧ FixedLimit T :=
  of_geometric_estimates hc rsw bk hrim bessel bulk rig sub charts
    (Collar.tangent_of_simple hc eq alt) (fans_of_single pieces)

end
end FixedChart
