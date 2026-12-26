-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Estimates
public import FixedChart.Statement

@[expose] public section

/-! # One conformal chart for critical site percolation
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open Block

/-- Theorem 1.1 with named geometry, percolation and scaling-limit inputs.
The stationary finiteness input refers only to the positive cell sum.
The triangular identification is expressed in terms of reference expectations. -/
theorem fixed_chart {T : PeriodicTriangulation} (hc : VertexCovered T) (wind : Nonempty (Winding.Index T))
    (hf : ∀ S, FaceTheorem S) (hcrit : ∀ S, RimCriterion S)
    (cone : VertexCovered T → ConeExistence T)
    (rsw : AllScalesRSWStatement T) (bk : ReimerInequality T PeriodicTriangulation.halfParam)
    (eq : Collar.RectangleEquality T) (alt : Collar.AlternatingSimpleBound T)
    (hrim : TypicalRims T)
    (bessel : InfiniteVolumeBesselStatement T) (stationary : StationaryFinite T)
    (bulk : BulkTransportStatement T) (rig : RigidityStatement T)
    (sub : SubtractionStatement T) (charts : Charts T) :
    FixedChartStatement T :=
  identified_limit stationary (chart_of_meanSquare hc bulk rig sub charts
    (mean_square_convergence hc wind hf hcrit cone rsw bk eq alt hrim bessel rig))

end
end FixedChart
