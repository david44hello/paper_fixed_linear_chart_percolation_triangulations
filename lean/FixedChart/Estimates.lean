-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Assemble
public import FixedChart.FullSum
public import FixedChart.Prescription
public import FixedChart.PolygonCut

@[expose] public section

/-! # The maximal inequality and mean-square convergence
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open Block
variable {T : PeriodicTriangulation}

theorem cover (hc : VertexCovered T) (wind : Nonempty (Winding.Index T))
    (hf : ∀ S, FaceTheorem S) (hcrit : ∀ S, RimCriterion S)
    (cone : VertexCovered T → ConeExistence T)
    (rsw : AllScalesRSWStatement T) (bk : ReimerInequality T PeriodicTriangulation.halfParam)
    (eq : Collar.RectangleEquality T) (alt : Collar.AlternatingSimpleBound T)
    (hrim : TypicalRims T) : GoodCover T := by
  obtain ⟨D⟩ := wind
  exact cover_of_fans hc rsw bk (Collar.tangent_of_simple hc eq alt)
    (fans_of_single (single_of_layout hc (Winding.parity hc D) (all_rims hrim)
      (layouts_of_splits hf hcrit (splits_of_triangles (triangulate (cone hc)
        (Winding.crosscut D) (vertex_splitting T))))))

/-- Theorem 2.1, including existence of an optimizing extension with
the complete rim sum. The geometric inputs are uncolored plane and
sphere facts and the cited rim criterion. Only the first companion
and the finite product inequality are used among probability inputs. -/
theorem maximal_inequality (hc : VertexCovered T) (wind : Nonempty (Winding.Index T))
    (hf : ∀ S, FaceTheorem S) (hcrit : ∀ S, RimCriterion S)
    (cone : VertexCovered T → ConeExistence T)
    (rsw : AllScalesRSWStatement T) (bk : ReimerInequality T PeriodicTriangulation.halfParam)
    (eq : Collar.RectangleEquality T) (alt : Collar.AlternatingSimpleBound T)
    (hrim : TypicalRims T) :
    Maximal T ∧ ∀ (p : Patch T) ω, WholeMaximum p ω := by
  have hm := maximal_of_dyadic hc rsw (dyadic hc rsw (cover hc wind hf hcrit cone rsw bk eq alt hrim))
  exact ⟨hm,fun p ω => whole_maximum p ω (attained hc rsw p ω)⟩

/-- Proposition 6.1 on every transport sequence. The stationary
subtraction and the compact chart family are unnecessary here. -/
theorem mean_square_convergence (hc : VertexCovered T) (wind : Nonempty (Winding.Index T))
    (hf : ∀ S, FaceTheorem S) (hcrit : ∀ S, RimCriterion S)
    (cone : VertexCovered T → ConeExistence T)
    (rsw : AllScalesRSWStatement T) (bk : ReimerInequality T PeriodicTriangulation.halfParam)
    (eq : Collar.RectangleEquality T) (alt : Collar.AlternatingSimpleBound T)
    (hrim : TypicalRims T)
    (bessel : InfiniteVolumeBesselStatement T) (rig : RigidityStatement T) :
    MeanSquare T := by
  apply mean_square hc rsw (all_rims hrim) bessel rig (RingCount.tight hc rsw bk)
  simpa using dyadic hc rsw (cover hc wind hf hcrit cone rsw bk eq alt hrim) 1

end
end FixedChart
