-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.FiniteColors
public import FixedChart.Tangent

@[expose] public section

/-! # Proper simple path formulations of the cited arm and rectangle estimates
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Collar

def simpleCut (T : PeriodicTriangulation) (n : ℂ) (r s : ℝ) (word : Fin 3 → Bool) :
    Set (Samples T s) :=
  {a | ∃ w : Fin 3 → Strip T n r s, (∀ i, (w i).path.IsPath) ∧ separate w ∧
    StrictMono (fun i => abscissa n (w i).contact) ∧
    (∀ i, ∀ v ∈ (w i).path.support, (paint T s a).1 v = word i) ∧
    (∀ i b, (paint T s a).2 ((w i).port b) = word i)}

/-- Finite graph form for the clipping construction. -/
def FiniteOrdered (T : PeriodicTriangulation) : Prop :=
  ∀ n : ℂ, ‖n‖ = 1 → ∀ r s : ℝ, 0 < r → r + 4*T.dMax < s →
    regular T r → regular T s → ∀ w,
    (coinLaw T s).real (simpleCut T n r s w) =
      (coinLaw T s).real (simpleCut T n r s word3BWB)

end Collar

end
end FixedChart
