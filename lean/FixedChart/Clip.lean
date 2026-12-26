-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.OrderedPaths

@[expose] public section

/-! # Incidences and straight segments of the cut rectangle
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Collar

theorem line_zero (x y : ℂ) : line x y 0 = x := by simp [line]
theorem line_one (x y : ℂ) : line x y 1 = y := by simp [line]
theorem line_flip (x y : ℂ) (t : ℝ) : line y x t = line x y (1-t) := by
  simp only [line,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem line_inj {x y : ℂ} (hne : x ≠ y) : Function.Injective (line x y) := by
  intro a b h
  have hz : ((a:ℂ)-b)*(x-y) = 0 := by
    unfold line at h
    push_cast at h
    linear_combination -h
  exact Complex.ofReal_injective (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne)))

variable (T : PeriodicTriangulation) (n : ℂ) (r s : ℝ)

variable {T n r s}

end Collar

end
end FixedChart
