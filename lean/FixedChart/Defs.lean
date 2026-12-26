-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import CriticalCharts.Zero
public import CriticalCharts.Support

@[expose] public section

/-! # The local maximum and the full fixed-chart statements
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

variable (T : PeriodicTriangulation)

variable {T}

/-- Proposition 6.1. The same transport sequence works for every
positive diameter cutoff and every smooth compactly supported real test. -/
def MeanSquare (T : PeriodicTriangulation) : Prop :=
  ∀ ε, Microscopic ε → ∀ a b, Transports T ε a b →
    ∀ β : ℝ, 0 < β → ∀ x R, 0 < R → ∀ f, IsTest x R f →
      Tendsto (fun n => largeEnergy T (parameter a b) f β (ε n)) atTop (𝓝 0)

def fixed (T : PeriodicTriangulation) : ℂ := -(T.Apq + theta₂ T) / ((T.Ap - theta T : ℝ) : ℂ)

/-- Theorem 1.1 and its energy characterization. FullLimit gives Cardy and
the three separate marginal limits with the triangular reference law. -/
def FixedLimit (T : PeriodicTriangulation) : Prop :=
  0 < T.Ap - theta T ∧
  Canonical T (fixed T) ∧ normalized T (fixed T) = 0 ∧
  (∀ z : ℂ, excess T z = (T.Ap - theta T) * ‖z - fixed T‖ ^ 2) ∧
  (∀ ε, Microscopic ε → ∀ a b, Transports T ε a b → parameter a b = fixed T) ∧
  FullLimit T (fixed T)

end
end FixedChart
