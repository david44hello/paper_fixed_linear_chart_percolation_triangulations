-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Glue
public import FixedChart.Rays
public import FixedChart.Inherit
public import FixedChart.WalkCurrent

@[expose] public section

/-! # Closing an arbitrary crosscut by the split cone
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open Block Chain
variable {T : PeriodicTriangulation} {p : Patch T} {B : Frontier p} {A : Diagram B}
  {C : Cap p} {x y : T.V} {D : DiskCells A} {P : List T.V} {g : Excursion B.D P}
  {i j : ℕ}

namespace Insertion

theorem surrounding (J : Insertion D C x y) (hg : Deep g)
    (hij : i < j) (hj : j ≤ (A.regions P g hg).len)
    (hi : (A.regions P g hg).atPos i = x) (he : (A.regions P g hg).atPos j = y)
    (u v : C.sphere.V) :
    hubBoundary C g u v ↔ boundary C.sphere (J.patch (A.regions P g hg)) u v := by
  rw [← flux_one,J.total_flux P g hg hij hj hi he]
  exact (hub_boundary_one (g := g) C
    (fun z hz => (J.copy.vertices z).mpr (g.contained hz)) u v).symm

theorem region (J : Insertion D C x y) (hg : Deep g)
    (hij : i < j) (hj : j ≤ (A.regions P g hg).len)
    (hi : (A.regions P g hg).atPos i = x) (he : (A.regions P g hg).atPos j = y) :
    Nonempty (FanRegion (A.regions P g hg) C i j) := by
  let I := A.regions P g hg
  let U : Set C.sphere.F := J.patch I
  have hb : ∀ u v, hubBoundary C g u v ↔ boundary C.sphere U u v :=
    J.surrounding hg hij hj hi he
  have ha : boundary C.sphere U (C.hub true) (C.up g.a) := (hb _ _).mp (Or.inl ⟨rfl,rfl⟩)
  have hc : boundary C.sphere U (C.up g.b) (C.hub true) :=
    (hb _ _).mp (Or.inr (Or.inl ⟨rfl,rfl⟩))
  have hadj {a b} (h : boundary C.sphere U a b) : C.sphere.G.Adj a b := by
    obtain ⟨_,_,h,_,_⟩ := h
    exact side_adj h
  exact ⟨⟨hadj ha,hadj hc,J.mark,U,J.join_mem I true,hb,
    J.sweeps_left I hij hj hi he ha,J.sweeps_right I hij hj hi he hc,
    J.inherited P g hg⟩⟩

end Insertion

/-- The remaining disk data concern only whole triangulations, before
any colors are sampled. -/
def Triangulated (T : PeriodicTriangulation) : Prop :=
  ∀ p : Patch T, p.d = T.dMax →
    ∃ (B : Frontier p) (A : Diagram B) (D : DiskCells A),
      ∀ x ∈ B.D.boundary, ∀ y ∈ B.D.boundary, x ≠ y → ∀ c : Bool,
        ∃ C : Cap p, C.color = c ∧ Nonempty (Insertion D C x y)

theorem splits_of_triangles (h : Triangulated T) : Splits T := by
  intro p hd
  obtain ⟨B,A,D,hD⟩ := h p hd
  refine ⟨B,A,fun x hx y hy hxy c => ?_⟩
  obtain ⟨C,hc,⟨J⟩⟩ := hD x hx y hy hxy c
  exact ⟨⟨C,hc,J.copy,fun _ _ hg _ _ hij hj hi he => J.region hg hij hj hi he⟩⟩

theorem from_triangles (hc : VertexCovered T) (par : PlaneParity T)
    (hf : ∀ S, FaceTheorem S) (hcrit : ∀ S, RimCriterion S)
    (tri : Triangulated T) (rsw : AllScalesRSWStatement T)
    (bk : ReimerInequality T PeriodicTriangulation.halfParam)
    (eq : Collar.RectangleEquality T) (alt : Collar.AlternatingSimpleBound T)
    (hrim : ComponentRimsStatement T) (bessel : InfiniteVolumeBesselStatement T)
    (bulk : BulkTransportStatement T) (rig : RigidityStatement T) (sub : SubtractionStatement T)
    (charts : Charts T) : Maximal T ∧ MeanSquare T ∧ FixedLimit T :=
  from_splits hc par hf hcrit (splits_of_triangles tri) rsw bk eq alt hrim bessel bulk rig sub charts

end
end FixedChart
