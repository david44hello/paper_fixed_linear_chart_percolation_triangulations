-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Estimates

@[expose] public section

/-! # The two collar scales and exact directed-edge recovery
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open Block Collar
variable {T : PeriodicTriangulation}

/-- Lemma 3.1, with any chosen set of centers on the boundary, including
all boundary points. The constants are uniform over these choices. -/
theorem collar_cost (hc : VertexCovered T) (eq : RectangleEquality T)
    (alt : AlternatingSimpleBound T) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧
      ∀ (p : Patch T) (D : FixedChart.Disk p) (A : Set ℂ) (δ h : ℝ), h < 1/1000 →
      0 < δ → δ < h/200 → p.d < δ*p.R/100 → L ≤ δ*p.R →
      DependsOnFinset (diskBad D A δ h) (collarSet p) ∧
      MeasurableSet (diskBad D A δ h) ∧
      T.critMeasure.real (diskBad D A δ h) ≤ C * (δ/h^2+h) := by
  have := FixedChart.prob T
  obtain ⟨C,L,hC,hL,h⟩ := bad_bound (tangent_of_simple hc eq alt)
  refine ⟨C,L,hC,hL,?_⟩
  intro p D A δ k hk hd hδ hm hl
  have hs := diskBad_local hc D A δ hk
  refine ⟨hs,?_,(measureReal_mono (diskBad_sub D A δ hk)).trans (h p δ k hk hd hδ hm hl)⟩
  let U := collarSet p
  have he : diskBad D A δ k = U.restrict ⁻¹' {a | extendFalse U a ∈ diskBad D A δ k} := by
    ext ω
    exact hs ω _ (fun v hv => by simp [extendFalse, Finset.restrict, hv, U])
  rw [he]
  exact (Finset.measurable_restrict U) MeasurableSet.of_discrete

/-- Lemma 3.2. No stochastic assumption on crossings is needed for
recovery. Under the finite-wall facts the assertion is pointwise in
the sample and simultaneous in all its extensions. -/
theorem two_fans (hc : VertexCovered T) (wind : Nonempty (Winding.Index T))
    (hf : ∀ S, FaceTheorem S) (hcrit : ∀ S, RimCriterion S)
    (cone : VertexCovered T → ConeExistence T) (hrim : TypicalRims T) :
    CoreMenu T := by
  obtain ⟨D⟩ := wind
  exact full_of_layout hc (Winding.parity hc D) (all_rims hrim)
    (layouts_of_splits hf hcrit (splits_of_triangles (triangulate (cone hc)
      (Winding.crosscut D) (vertex_splitting T))))

end
end FixedChart
