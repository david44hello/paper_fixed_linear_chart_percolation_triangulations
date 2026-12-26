-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.UniformMean
public import FixedChart.Combine
public import FixedChart.Mesh
public import FixedChart.Chart

@[expose] public section

/-! # Transport along the common sequence and convergence in mean square
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation}

/-- Local form of Proposition 6.1. Only the fourth moment is needed. -/
theorem local_mean (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (hrim : ComponentRimsStatement T) (bessel : InfiniteVolumeBesselStatement T)
    (rig : RigidityStatement T) (tight : Tight T) (fourth : Moment T 2) : LocalMean T := by
  have := prob T
  intro ε he a b ht β _ x s hs hb g hg
  obtain ⟨hi,ha,heq,hμ,_⟩ := rig ε he a b ht
  obtain ⟨B,hB⟩ := energy_second hc rsw hrim bessel fourth he hs hb hg hμ
  simp only [mean_energy]
  refine uniform_mean (P := T.critMeasure) (fun n => energy T (parameter a b) g β (ε n))
    (fun n ω => (contributing T (parameter a b) g β (ε n) ω).ncard)
    (fun n => (plane T (ε n) x s g).failure a b)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => energy_nonneg T _ _ _ _ _)
    (hB.mono fun _ h => ⟨h.1,h.2.1⟩) ⟨B,hB.mono fun _ h => h.2.2⟩
    (count_tight hc rsw hrim tight he hs hb hg hμ) ?_ ?_
  · intro ξ hξ δ hδ
    filter_upwards [ht x s hs g hg ξ hξ δ hδ] with n hn
    exact hn (plane T (ε n) x s g) (Or.inl rfl)
  · filter_upwards [maximum_control hrim he hs hb hg hi ha heq hμ] with n hn
    exact Eventually.of_forall hn

/-- Proposition 6.1 from the tight count of Lemma 4.1 and the fourth-order
case of Theorem 2.1. The test partition may depend on the fixed cutoff. -/
theorem mean_square (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (hrim : ComponentRimsStatement T) (bessel : InfiniteVolumeBesselStatement T)
    (rig : RigidityStatement T) (tight : Tight T) (fourth : Moment T 2) : MeanSquare T :=
  combine_mean bessel (local_mean hc rsw hrim bessel rig tight fourth)

/-- The complete final-section deduction given the count and fourth moment. -/
theorem limit_of_fourth (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (hrim : ComponentRimsStatement T) (bessel : InfiniteVolumeBesselStatement T)
    (bulk : BulkTransportStatement T) (rig : RigidityStatement T) (sub : SubtractionStatement T)
    (charts : Charts T) (tight : Tight T) (fourth : Moment T 2) : FixedLimit T :=
  chart_of_meanSquare hc bulk rig sub charts (mean_square hc rsw hrim bessel rig tight fourth)

end
end FixedChart
