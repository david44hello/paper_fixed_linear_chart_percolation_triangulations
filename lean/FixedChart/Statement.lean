-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Laws
public import FixedChart.Tiles
public import FixedChart.Intensities

@[expose] public section

/-! # The fixed chart with its normalization and reference laws
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

/-- Theorem 1.1, together with the energy identities of Section 6.
The three marginal expectations are identified by the triangular reference.
No joint law or simultaneous coupling of the limits is imposed. -/
def FixedChartStatement (T : PeriodicTriangulation) : Prop :=
  FixedLimit T ∧
  Real.sqrt 3 ≤ T.Ap - theta T ∧ ‖theta₂ T‖ ≤ theta T ∧
  (∀ᵐ ω ∂T.critMeasure, Summable (cellEnergy T ω) ∧
    Summable (fun l => ‖cellSquare T ω l‖)) ∧
  Integrable (fun ω => ∑' l, cellEnergy T ω l) T.critMeasure ∧
  Integrable (fun ω => ∑' l, cellSquare T ω l) T.critMeasure ∧
  0 < LinearMap.det (chartMap (fixed T)) ∧
  (∃ e : ℂ ≃L[ℝ] ℂ, ∀ x, e x = x + fixed T * conj x) ∧
  (∀ ε > 0, ∀ ω, crossed T (CriticalCharts.embedding T ε (fixed T)) ω ∈ quadSpace) ∧
  (∃ E, ReferenceLaws E) ∧
  ∀ E, ReferenceLaws E → ∀ ε, Microscopic ε →
    CardyAlong T ε (fun _ => fixed T) ∧
    Converges T (embeddings T ε (fun _ => fixed T)) E

theorem identified_limit {T : PeriodicTriangulation} (hs : StationaryFinite T)
    (hf : FixedLimit T) : FixedChartStatement T := by
  have hl := hf.2.2.2.2.2
  obtain ⟨hd,he⟩ := chart_positive hl.1
  refine ⟨hf,?_,norm_theta₂_le_theta hs,?_,hs.2,hs.integrable_square,hd,he,
    fun ε hε => quad_membership T ε hε _ hl.1,has_reference hf,?_⟩
  · have hzero := hf.2.2.2.1 0
    have hx : 0 ≤ excess T 0 := hzero.symm ▸ mul_nonneg hf.1.le (sq_nonneg _)
    have hb : 0 ≤ T.Aq - theta T := by simpa [excess] using hx
    linarith [T.Ap_sub_Aq]
  · exact hs.1.and hs.square_absSummable
  · intro E hr ε hε
    exact ⟨(hl.2 ε hε).1, identify (hl.2 ε hε).2 hr⟩

end
end FixedChart
