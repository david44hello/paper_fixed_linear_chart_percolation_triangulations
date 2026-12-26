-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Lift
public import FixedChart.BlockLink
public import FixedChart.ProjectFace
public import FixedChart.Menu

@[expose] public section

/-! # Selection of the face by the rotation at the split hub
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open Block
variable {T : PeriodicTriangulation} {p : Patch T} {B : Frontier p} {A : Diagram B}
  {C : Cap p} {P : List T.V} {g : Excursion B.D P} {η ω : T.V → Bool} {i j : ℕ} {c : Bool}

theorem recover_face (hf : FaceTheorem C.sphere) (hr : RimCriterion C.sphere)
    (hc : Copy A C) (hg : Deep g) (he : Extends p ω η) (hcol : C.color = c)
    (hmono : ∀ v ∈ g.w.support, η v = c) (R : FanRegion (A.regions P g hg) C i j)
    (hij : i < j) (hj : j ≤ (A.regions P g hg).len) :
    Nonempty (FacePath (A.regions P g hg) C ω η c i j) := by
  let I := A.regions P g hg
  obtain ⟨Q,hQa,_,hstep,hblack⟩ := lift_cycle hc hg he hcol hmono R
  have hw : C.spins ω (C.hub false) = !c := by simp [C.spin_hub,hcol]
  obtain ⟨F⟩ := marked_facet hf hr Q R.mark hblack hw
  have hb : ∀ u v, Q.step u v ↔ boundary C.sphere R.U u v :=
    fun u v => (hstep u v).trans (R.rim _ _)
  obtain ⟨x,hx,ha⟩ := F.exits hb R.marked R.start
  obtain ⟨z,hz,hd⟩ := F.returns hw hb R.marked R.finish
  let y := I.len-z
  have hy : j ≤ y := by unfold y I; omega
  have hyl : y ≤ I.len := Nat.sub_le _ _
  have hx' : I.atPos x ∈ A.right P g hg := A.lateral P g hg x (hx.trans (hij.le.trans hj))
  have hret (k) (hk : k ≤ I.len) : I.atPos k ∈ C.retained :=
    (hc.vertices _).mpr (A.included P g hg (A.lateral P g hg k hk))
  obtain ⟨w,hp,hw',ht⟩ := project_face hc hg he hcol R F hb
    (hret x (hx.trans (hij.le.trans hj))) (hret y hyl) ha hd
  have hu : C.up (I.atPos x) ∈ F.K := by
    rw [show C.up (I.atPos x) = F.P.a from ha]
    exact F.inBlock (Or.inr F.P.path.start_mem_support)
  have hqa : C.up g.a ∈ F.K := by
    rw [← hQa]
    exact F.contains (Or.inr Q.path.start_mem_support)
  have link := block_link hc hg he hcol hx' F.block.2.1 (fun _ h => F.block.1 h) hu hqa
  exact ⟨⟨x,y,hx,hy,hyl,w,hp,hw',link,F.label,F.active,ht⟩⟩

/-- The disk geometry and split are separated from every monochromatic
argument. They make no reference to a choice of a block or a face. -/
def Splits (T : PeriodicTriangulation) : Prop :=
  ∀ p : Patch T, p.d = T.dMax →
    ∃ (B : Frontier p) (A : Diagram B),
      ∀ x ∈ B.D.boundary, ∀ y ∈ B.D.boundary, x ≠ y →
        ∀ c, Nonempty (Fission A x y c)

theorem layouts_of_splits (hf : ∀ S, FaceTheorem S) (hr : ∀ S, RimCriterion S)
    (splits : Splits T) : Layouts T := by
  intro p hd
  obtain ⟨B,A,h⟩ := splits p hd
  refine ⟨B,⟨⟨A.regions,?_⟩⟩⟩
  intro x hx y hy hxy c
  obtain ⟨f⟩ := h x hx y hy hxy c
  refine ⟨f.C,?_⟩
  intro ω η he P g hg hmono I i j hij hj hix hjy
  obtain ⟨R⟩ := f.sector P g hg i j hij hj hix hjy
  exact recover_face (hf _) (hr _) f.copy hg he f.color hmono R hij hj

theorem from_splits (hc : VertexCovered T) (par : PlaneParity T)
    (hf : ∀ S, FaceTheorem S) (hcrit : ∀ S, RimCriterion S)
    (splits : Splits T) (rsw : AllScalesRSWStatement T)
    (bk : ReimerInequality T PeriodicTriangulation.halfParam)
    (eq : Collar.RectangleEquality T) (alt : Collar.AlternatingSimpleBound T)
    (hrim : ComponentRimsStatement T) (bessel : InfiniteVolumeBesselStatement T)
    (bulk : BulkTransportStatement T) (rig : RigidityStatement T) (sub : SubtractionStatement T)
    (charts : Charts T) : Maximal T ∧ MeanSquare T ∧ FixedLimit T :=
  via_layout hc par (layouts_of_splits hf hcrit splits) rsw bk eq alt hrim bessel
    bulk rig sub charts

end
end FixedChart
