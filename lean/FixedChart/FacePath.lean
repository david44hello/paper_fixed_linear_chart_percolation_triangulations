-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Frontier

@[expose] public section

/-! # A planar path read from a spherical label
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open _root_.FixedChart.Count
variable {T : PeriodicTriangulation} {p : Patch T}

namespace Cap

/-- Identification of an original vertex, excluding the two new hubs. -/
def identifies (C : Cap p) (v : C.sphere.V) (x : T.V) : Prop :=
  ∃ u : ↥C.retained, u.val = x ∧ C.vertex v = Sum.inl u

def originalEdge (C : Cap p) (L : SphereLabel C.sphere) (x y : T.V) : Prop :=
  ∃ a b, C.identifies a x ∧ C.identifies b y ∧ taggedEdge C.sphere L a b

theorem identifies_inj {C : Cap p} {u v : C.sphere.V} {x : T.V}
    (hu : C.identifies u x) (hv : C.identifies v x) : u = v := by
  obtain ⟨a,hax,ha⟩ := hu
  obtain ⟨b,hbx,hb⟩ := hv
  apply C.vertex.injective
  rw [ha,hb,Subtype.ext (hax.trans hbx.symm)]

theorem original_iff (C : Cap p) (L : SphereLabel C.sphere) (t : ↥p.w.support) (j : Fin 3) :
    C.originalEdge L (T.triVerts t.val (j+2)) (T.triVerts t.val (j+1)) ↔
      sphereBit C.sphere L (C.face t).val j := by
  have hu : C.identifies (C.sphere.verts (C.face t).val (j+2)) (T.triVerts t.val (j+2)) :=
    C.same t (j+2)
  have hv : C.identifies (C.sphere.verts (C.face t).val (j+1)) (T.triVerts t.val (j+1)) :=
    C.same t (j+1)
  constructor
  · rintro ⟨a,b,ha,hb,f,k,ht,he,hc,hx,hy⟩
    obtain ⟨h₁,h₂⟩ := C.sphere.oriented_edge_unique
      (hy.trans (identifies_inj hb hv)) (hx.trans (identifies_inj ha hu))
    subst f k
    exact ⟨ht,he,hc⟩
  · rintro ⟨ht,he,hc⟩
    exact ⟨_,_,hu,hv,_,_,ht,he,hc,rfl,rfl⟩
end Cap

variable {B : Frontier p} {P : List T.V} {g : Excursion B.D P} {ω η : T.V → Bool}
  {c : Bool} {l : T.Label} {δ h : ℝ}

/-- Geometric output needed from the sphere. It refers to the entire
planar part of the facial walk, before comparing any core edges. -/
structure FacePath (I : Sector B g) (C : Cap p) (ω η : T.V → Bool)
    (c : Bool) (i j : ℕ) where
  src : ℕ
  dst : ℕ
  source : src ≤ i
  target : j ≤ dst
  last : dst ≤ I.len
  w : T.G.Walk (I.atPos src) (I.atPos dst)
  simple : w.IsPath
  trace : Along I.side η c w
  linked : ConnectedToPiece I.side η c (I.atPos src)
  label : SphereLabel C.sphere
  active : label ∈ C.sphere.labelsOf (C.spins ω)
  planar : ∀ u v, C.originalEdge label u v ↔ UsesStep w.support u v

theorem FacePath.draws_of_ends (hc : VertexCovered T) (par : PlaneParity T)
    (rims : ComponentRimsStatement T) (hr : T.IsRimOfLabel η c l P) (he : Exits p P)
    (hg : Deep g) (H : Good B.D ω η δ h) {I : Sector B g} {C : Cap p} {i j : ℕ}
    (F : FacePath I C ω η c i j)
    (hs : AtEnd I.side g.a (I.atPos F.src) δ)
    (ht : AtEnd I.side g.b (I.atPos F.dst) δ) : draws C ω g := by
  refine ⟨F.label,F.active,fun t k => ?_⟩
  rw [← C.original_iff,F.planar]
  exact (core_agreement hc par rims hr he hg H hs ht F.linked F.trace F.simple t k).symm

end
end FixedChart
