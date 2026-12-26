-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.List
public import FixedChart.WalkSector

@[expose] public section

/-! # Uniform selection of the two fan cuts and the cap
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation}

open _root_.FixedChart.Count

/-- Segment contact with the closed core, including contact between
its endpoints. -/
def meets (p : Patch T) (u v : T.V) : Prop :=
  T.G.Adj u v ∧ ∃ z ∈ closedSeg (T.pos u) (T.pos v), ‖z - p.x‖ ≤ p.R/4

theorem meets_near {p : Patch T} {u v : T.V} (h : meets p u v) :
    ‖T.pos u - p.x‖ ≤ p.R/3 := by
  obtain ⟨hadj,z,⟨t,ht,ht',rfl⟩,hz⟩ := h
  have hu : ‖T.pos u - ((1 - t : ℝ) * (T.pos u : ℂ) + (t : ℂ)*T.pos v)‖ ≤ p.d := by
    rw [show T.pos u - (((1-t : ℝ) : ℂ)*T.pos u + (t : ℂ)*T.pos v) =
      (t : ℂ) * (T.pos u - T.pos v) by push_cast; ring,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans
      ((T.edge_dist_le_dMax hadj).trans p.edges)
  have htri := dist_triangle (T.pos u)
    (((1-t : ℝ) : ℂ)*T.pos u + (t : ℂ)*T.pos v) p.x
  simp only [dist_eq_norm] at htri
  linarith only [hu,hz,htri,p.size,p.edges,T.dMax_pos]

variable {p : Patch T} {D : FixedChart.Disk p} {P : List T.V}

/-- Every piece visiting the core along a segment is deep. -/
theorem deep_of_contact (g : Excursion D P) {u v : T.V}
    (hs : UsesStep g.w.support u v) (hm : meets p u v) : Deep g :=
  ⟨u,(step_mem hs).1,meets_near hm⟩

def recovers (C : Cap p) (ω : T.V → Bool) (g : Excursion D P) : Prop :=
  ∃ L : SphereLabel C.sphere, L ∈ C.sphere.labelsOf (C.spins ω) ∧
    ∀ u v, meets p u v → (C.originalEdge L u v ↔ UsesStep g.w.support u v)

/-- The same cap realizes the full core trace and all supported tags. -/
theorem FacePath.recovers_of_ends {B : Frontier p} {g : Excursion B.D P}
    {ω η : T.V → Bool} {l : T.Label} {c : Bool} {δ h : ℝ}
    (hc : VertexCovered T) (par : PlaneParity T)
    (rims : ComponentRimsStatement T) (hr : T.IsRimOfLabel η c l P) (he : Exits p P)
    (hg : Deep g) (H : Good B.D ω η δ h) {I : Sector B g} {C : Cap p} {i j : ℕ}
    (F : FacePath I C ω η c i j)
    (hs : AtEnd I.side g.a (I.atPos F.src) δ)
    (ht : AtEnd I.side g.b (I.atPos F.dst) δ) : recovers C ω g ∧ draws C ω g := by
  refine ⟨⟨F.label,F.active,?_⟩,F.draws_of_ends hc par rims hr he hg H hs ht⟩
  intro u v hm
  obtain ⟨_,_,M,A,B',U,V,hg',hw,hA,hB,hU,hV⟩ := common_middle hc par rims hr he hg H
    hs ht F.linked F.trace F.simple
  rw [F.planar,core_step_iff_middle (p := p) hw hU hV (meets_near hm),
      core_step_iff_middle (p := p) hg' hA hB (meets_near hm)]

/-- Lemma 3.2. The list is uniform over all extensions and pieces.
Only the trimmed exclusions in the selected disk are required. -/
def CoreMenu (T : PeriodicTriangulation) : Prop :=
  ∀ δ h : ℝ, 0 < δ → δ < h/200 → h < 1/1000 →
    ∃ (M : ℕ) (R : ℝ), 0 < R ∧ ∀ p : Patch T, p.d = T.dMax → R < p.R →
      ∃ (D : FixedChart.Disk p) (n : ℕ), n ≤ M ∧ ∃ C : Fin n → Cap p,
        ∀ ω, ω ∉ Collar.diskBad D (T.pos '' D.boundary) δ h →
        ∀ η, Extends p ω η → ∀ (l : T.Label) c P, T.IsRimOfLabel η c l P → Exits p P →
        ∀ g : Excursion D P, Deep g → ∃ i, recovers (C i) ω g ∧ draws (C i) ω g

/-- The cut set is fixed for the whole sample space. For each configuration
and each deep piece only the ordered pair of cuts and the hub color vary. -/
theorem full_of_layout (hc : VertexCovered T) (par : PlaneParity T)
    (rims : ComponentRimsStatement T) (layouts : Layouts T) : CoreMenu T := by
  intro δ h hδ hgap hh
  obtain ⟨C,hC,hL⟩ := cycle_length hc
  obtain ⟨M,r,hr,hmark⟩ := cycle_partition T C T.dMax δ hC le_rfl hδ
  let R := max r (max (400*T.dMax) (100*T.dMax/δ))
  refine ⟨M*M*2,R,hr.trans_le (le_max_left _ _),?_⟩
  intro p hd hp
  unfold R at hp
  rw [max_lt_iff,max_lt_iff] at hp
  obtain ⟨hr',hl,hm⟩ := hp
  have hmesh : p.d < δ*p.R/100 := by
    rw [hd]
    linarith [(div_lt_iff₀ hδ).mp hm]
  obtain ⟨B,⟨L⟩⟩ := layouts p hd
  obtain ⟨S,hS,hsub,_,hchoose⟩ := hmark p.R hr' _ B.simple (hL _ hd hl B)
  obtain ⟨n,hn,D,hD⟩ := finite_menu L S hsub
  refine ⟨B.D,n,hn.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hS hS)),D,?_⟩
  intro ω hw η he l c P hP hout g hg
  have H : Good B.D ω η δ h := ⟨he,hh,hδ,hgap,hmesh,hw⟩
  let I := L.regions P g hg
  have hlong : 2*(δ*p.R) < (I.len : ℝ)*T.dMax := by
    rw [← hd]
    exact I.long hc par rims hP hout hg H
  obtain ⟨i,j,hij,hj,hiS,hjS,hne,_,_,_,hia,hjb⟩ := hchoose I.start I.len I.shortTurn hlong
  obtain ⟨k,hk⟩ := hD _ hiS _ hjS hne c
  obtain ⟨F⟩ := hk ω η he P g hg (fun _ ht => g.mono hP ht) i j hij hj rfl rfl
  refine ⟨k,F.recovers_of_ends hc par rims hP hout hg H ?_ ?_⟩
  · apply I.from_start (F.source.trans (hij.le.trans hj))
    intro t ht
    rw [← I.first]
    exact hia t (ht.trans F.source)
  · apply I.from_end F.last
    intro t ht ht'
    rw [← I.last]
    exact hjb t (F.target.trans ht) ht'

theorem single_of_layout (hc : VertexCovered T) (par : PlaneParity T)
    (rims : ComponentRimsStatement T) (layouts : Layouts T) : SinglePiece T := by
  intro δ h hδ hgap hh
  obtain ⟨M,R,hR,h⟩ := full_of_layout hc par rims layouts δ h hδ hgap hh
  refine ⟨M,R,hR,fun p hd hp => ?_⟩
  obtain ⟨D,n,hn,C,hC⟩ := h p hd hp
  refine ⟨D,n,hn,C,fun ω hw η he l c P hP hout g hg => ?_⟩
  obtain ⟨i,_,hi⟩ := hC ω (fun h' => hw (Collar.diskBad_sub _ _ _ hh h')) η he l c P hP hout g hg
  exact ⟨i,hi⟩

/-- Conditional reduction with both geometric and published inputs
explicit. In particular, layouts are separate from the three-arm law. -/
theorem via_layout (hc : VertexCovered T) (par : PlaneParity T)
    (layouts : Layouts T) (rsw : AllScalesRSWStatement T)
    (bk : ReimerInequality T PeriodicTriangulation.halfParam)
    (eq : Collar.RectangleEquality T) (alt : Collar.AlternatingSimpleBound T)
    (hrim : ComponentRimsStatement T) (bessel : InfiniteVolumeBesselStatement T)
    (bulk : BulkTransportStatement T) (rig : RigidityStatement T) (sub : SubtractionStatement T)
    (charts : Charts T) : Maximal T ∧ MeanSquare T ∧ FixedLimit T :=
  via_single_visit hc rsw bk eq alt hrim bessel bulk rig sub charts
    (single_of_layout hc par hrim layouts)

end
end FixedChart
