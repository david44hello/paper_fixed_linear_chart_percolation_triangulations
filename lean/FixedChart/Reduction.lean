-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Cover
public import FixedChart.Tangent
public import FixedChart.Collect
public import FixedChart.Escape

@[expose] public section

/-! # Reduction to the geometric reconstruction of a single visit
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation}

theorem cover_of_piece (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (bk : ReimerInequality T PeriodicTriangulation.halfParam)
    (colors : Collar.OrderedColors T) (alt : Collar.AlternatingBound T)
    (pieces : SinglePiece T) : GoodCover T :=
  cover_of_fans hc rsw bk (Collar.tangent_bound colors alt) (fans_of_single pieces)

/-- Theorem 2.1 conditional on the geometric reconstruction of a single
visit. The probability inputs are from I. -/
theorem maximal_of_piece (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (bk : ReimerInequality T PeriodicTriangulation.halfParam)
    (colors : Collar.OrderedColors T) (alt : Collar.AlternatingBound T)
    (pieces : SinglePiece T) : Maximal T :=
  maximal_of_dyadic hc rsw (dyadic hc rsw (cover_of_piece hc rsw bk colors alt pieces))

/-- Both main statements and the convergence in mean square, conditional
on the single-visit argument and the displayed inputs from I, II and III. -/
theorem of_single_piece (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (bk : ReimerInequality T PeriodicTriangulation.halfParam)
    (colors : Collar.OrderedColors T) (alt : Collar.AlternatingBound T)
    (hrim : ComponentRimsStatement T) (bessel : InfiniteVolumeBesselStatement T)
    (bulk : BulkTransportStatement T) (rig : RigidityStatement T) (sub : SubtractionStatement T)
    (charts : Charts T) (pieces : SinglePiece T) :
    Maximal T ∧ MeanSquare T ∧ FixedLimit T :=
  of_cover hc rsw bk hrim bessel bulk rig sub charts (cover_of_piece hc rsw bk colors alt pieces)

end
end FixedChart
