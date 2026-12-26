-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.RightHalf
public import FixedChart.ArcPair
public import FixedChart.ConeCurrent

@[expose] public section

/-! # Polygonal crosscut division from the winding-number input
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Winding

theorem crosscut {T : PeriodicTriangulation} (D : Index T) : CrosscutTheorem T := by
  intro p M a b q h
  obtain ⟨A⟩ := arcs h.2.2.1 h.2.2.2.1 h.2.1
  apply divide_along h A D
  intro f
  rw [current,polygon_current M A.start,← A.total f,neg_sub]

end Winding
end
end FixedChart
