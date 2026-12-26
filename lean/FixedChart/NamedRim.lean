-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Excursions

@[expose] public section

/-! # Recovering a single spherical cycle with its global tag identity
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open Block _root_.FixedChart.Count
variable {T : PeriodicTriangulation} {p : Patch T} {B : Frontier p} {A : Diagram B}
  {C : Cap p} {P : List T.V} {g : Excursion B.D P} {η ω : T.V → Bool} {i j : ℕ} {c : Bool}

theorem recover_cycle (hf : FaceTheorem C.sphere) (hr : RimCriterion C.sphere)
    (hc : Copy A C) (hg : Deep g) (he : Extends p ω η) (hcol : C.color = c)
    (hmono : ∀ v ∈ g.w.support, η v = c) (R : FanRegion (A.regions P g hg) C i j)
    (hij : i < j) (hj : j ≤ (A.regions P g hg).len) :
    ∃ f : FacePath (A.regions P g hg) C ω η c i j, ∃ Z : Cycle C.sphere.G (C.hub true),
      (∀ v ∈ Z.points, C.spins ω v = c) ∧
      ∀ u v, taggedEdge C.sphere f.label u v ↔ Z.step u v := by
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
  exact ⟨⟨x,y,hx,hy,hyl,w,hp,hw',link,F.label,F.active,ht⟩,F.P,
    fun v hv => F.block.1 (F.inBlock hv),F.tags⟩

/-- A single label witnesses both the global oriented cycle and the
restricted trace on every segment touching the core. -/
def NamedRim (C : Cap p) (ω : T.V → Bool) (c : Bool) (g : Excursion B.D P) : Prop :=
  ∃ L ∈ C.sphere.labelsOf (C.spins ω), ∃ Z : Cycle C.sphere.G (C.hub true),
    (∀ v ∈ Z.points, C.spins ω v = c) ∧
    (∀ u v, taggedEdge C.sphere L u v ↔ Z.step u v) ∧
    (∀ u v, meets p u v → (C.originalEdge L u v ↔ UsesStep g.w.support u v)) ∧
    (∀ (t : ↥p.w.support) (k : Fin 3), sphereBit C.sphere L (C.face t).val k ↔
      UsesStep g.w.support (T.triVerts t.val (k+2)) (T.triVerts t.val (k+1)))

theorem named_trace {δ h : ℝ} {l : T.Label}
    (hc : VertexCovered T) (par : PlaneParity T)
    (rims : ComponentRimsStatement T) (hr : T.IsRimOfLabel η c l P) (he : Exits p P)
    (hg : Deep g) (H : Good B.D ω η δ h) {I : Sector B g}
    (F : FacePath I C ω η c i j) (Z : Cycle C.sphere.G (C.hub true))
    (hz : ∀ v ∈ Z.points, C.spins ω v = c)
    (htg : ∀ u v, taggedEdge C.sphere F.label u v ↔ Z.step u v)
    (hs : AtEnd I.side g.a (I.atPos F.src) δ)
    (ht : AtEnd I.side g.b (I.atPos F.dst) δ) : NamedRim C ω c g := by
  refine ⟨F.label,F.active,Z,hz,htg,?_,?_⟩
  · intro u v hm
    obtain ⟨_,_,M,A,B',U,V,hg',hw,hA,hB,hU,hV⟩ := common_middle hc par rims hr he hg H
      hs ht F.linked F.trace F.simple
    rw [F.planar,core_step_iff_middle (p := p) hw hU hV (meets_near hm),
        core_step_iff_middle (p := p) hg' hA hB (meets_near hm)]
  · intro t k
    rw [← C.original_iff,F.planar]
    exact (core_agreement hc par rims hr he hg H hs ht F.linked F.trace F.simple t k).symm

end
end FixedChart
