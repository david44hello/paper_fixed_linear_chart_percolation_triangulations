-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Defs
public import FixedChart.DiskEvent
public import FixedChart.Cone
public import FixedChart.CutUnique
public import FixedChart.Separation
public import FixedChart.Excursions

@[expose] public section

/-! # Trimmed witnesses using the retained edges of a polygon
Version 1. -/

set_option autoImplicit false

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical Sym2

namespace FixedChart
noncomputable section

namespace Collar

variable {T : PeriodicTriangulation} {p : Patch T}

/-- The closed polygon contains every ambient edge between its retained
vertices. In particular, there are no exterior chords of its boundary. -/
def Induced (M : Polygon p) : Prop :=
  ∀ u ∈ M.B.D.inside ∪ M.B.D.boundary,
    ∀ v ∈ M.B.D.inside ∪ M.B.D.boundary,
      T.G.Adj u v → s(u,v) ∈ M.edges

/-- Three disjoint trimmed monochromatic witnesses in the closed polygon.
Every step of each walk must be a retained edge. -/
def retainedTrimmed (M : Polygon p) (A : Set ℂ) (u s : ℝ) :=
  {ω : T.V → Bool | ∃ a ∈ A, p.R - 2*p.d ≤ ‖a - p.x‖ ∧ ‖a - p.x‖ ≤ p.R + 2*p.d ∧
    ∃ S : Fin 3 → Set T.V, Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      ∀ i, ∃ (v w : T.V) (q : T.G.Walk v w) (b : Bool),
        ‖T.pos v - a‖ ≤ 10*u*p.R + p.d ∧ s-p.d ≤ ‖T.pos w - a‖ ∧
        (∀ x y, Count.UsesStep q.support x y → s(x,y) ∈ M.edges) ∧
        ∀ z ∈ q.support, z ∈ S i ∧ z ∈ M.B.D.inside ∪ M.B.D.boundary ∧
          10*u*p.R-p.d ≤ ‖T.pos z - a‖ ∧ ‖T.pos z - a‖ ≤ s+p.d ∧ ω z = b}

/-- Failure of either of the two geometric collar exclusions. -/
def retainedBad (M : Polygon p) (A : Set ℂ) (δ h : ℝ) :=
  retainedTrimmed M A δ (h*p.R) ∪ retainedTrimmed M A h (p.R/4)

theorem retainedTrimmed_sub (M : Polygon p) (A : Set ℂ) (u s : ℝ) :
    retainedTrimmed M A u s ⊆ trimmed M.B.D A u s := by
  rintro ω ⟨a,hm,ha,ho,S,hS,h⟩
  refine ⟨a,hm,ha,ho,S,hS,fun i => ?_⟩
  obtain ⟨v,w,q,b,hv,hw,_,hq⟩ := h i
  exact ⟨v,w,q,b,hv,hw,hq⟩

theorem retainedBad_sub (M : Polygon p) (A : Set ℂ) (δ h : ℝ) :
    retainedBad M A δ h ⊆ diskBad M.B.D A δ h :=
  Set.union_subset_union (retainedTrimmed_sub M A δ (h*p.R))
    (retainedTrimmed_sub M A h (p.R/4))

theorem retainedTrimmed_iff (M : Polygon p) (hind : Induced M)
    (A : Set ℂ) (u s : ℝ) :
    retainedTrimmed M A u s = trimmed M.B.D A u s := by
  refine Set.Subset.antisymm (retainedTrimmed_sub M A u s) ?_
  rintro ω ⟨a,hm,ha,ho,S,hS,h⟩
  refine ⟨a,hm,ha,ho,S,hS,fun i => ?_⟩
  obtain ⟨v,w,q,b,hv,hw,hq⟩ := h i
  refine ⟨v,w,q,b,hv,hw,?_,hq⟩
  intro x y hxy
  obtain ⟨hx,hy⟩ := step_mem hxy
  exact hind x (hq x hx).2.1 y (hq y hy).2.1 (step_adjacency q hxy)

/-- On an induced polygon the geometric and vertex-based exclusions agree
at both scales, pointwise in the configuration. -/
theorem retained_iff (M : Polygon p) (hind : Induced M) (A : Set ℂ) (δ h : ℝ) :
    retainedBad M A δ h = diskBad M.B.D A δ h := by
  unfold retainedBad diskBad
  rw [retainedTrimmed_iff M hind A δ (h*p.R),
    retainedTrimmed_iff M hind A h (p.R/4)]

theorem retainedTrimmed_local (hc : VertexCovered T) (M : Polygon p)
    (A : Set ℂ) (u : ℝ) {s : ℝ} (hs : s ≤ p.R/4) :
    DependsOnFinset (retainedTrimmed M A u s) (collarSet p) := by
  have transfer (ω η : T.V → Bool) (he : ∀ z ∈ collarSet p, ω z = η z)
      (hw : ω ∈ retainedTrimmed M A u s) : η ∈ retainedTrimmed M A u s := by
    obtain ⟨a,hm,ha,ho,S,hS,h⟩ := hw
    refine ⟨a,hm,ha,ho,S,hS,fun i => ?_⟩
    obtain ⟨v,w,q,b,hv,hw,hedges,hq⟩ := h i
    refine ⟨v,w,q,b,hv,hw,hedges,?_⟩
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hq z hz
    have hsh := in_collar M.B.D ha h₂ hs h₄
    have hc' : z ∈ collarSet p := Finset.mem_filter.mpr
      ⟨(frozen_mem hc p z).mpr (by linarith [hsh.2,p.edges,T.dMax_pos]),hsh.1⟩
    exact ⟨h₁,h₂,h₃,h₄,(he z hc').symm.trans h₅⟩
  exact fun ω η he => ⟨transfer ω η he,transfer η ω (fun v hv => (he v hv).symm)⟩

theorem retainedBad_local (hc : VertexCovered T) (M : Polygon p) (A : Set ℂ)
    (δ : ℝ) {h : ℝ} (hh : h < 1/1000) :
    DependsOnFinset (retainedBad M A δ h) (collarSet p) := by
  have hs : h*p.R ≤ p.R/4 := by
    linarith [mul_lt_mul_of_pos_right hh (RingCount.radius_pos p),RingCount.radius_pos p]
  intro ω η he
  exact or_congr (retainedTrimmed_local hc M A δ hs ω η he)
    (retainedTrimmed_local hc M A h le_rfl ω η he)

theorem retainedBad_measurable (hc : VertexCovered T) (M : Polygon p) (A : Set ℂ)
    (δ : ℝ) {h : ℝ} (hh : h < 1/1000) :
    MeasurableSet (retainedBad M A δ h) := by
  have hs := retainedBad_local hc M A δ hh
  let U := collarSet p
  have he : retainedBad M A δ h =
      U.restrict ⁻¹' {a | extendFalse U a ∈ retainedBad M A δ h} := by
    ext ω
    exact hs ω _ (fun v hv => by simp [extendFalse, Finset.restrict, hv, U])
  rw [he]
  exact (Finset.measurable_restrict U) MeasurableSet.of_discrete

/-- Lemma 3.1 for geometric witnesses. The same constants work uniformly
over all polygons and all sets of centers, including polygons with
exterior chords. -/
theorem retained_cost (hc : VertexCovered T) (eq : RectangleEquality T)
    (alt : AlternatingSimpleBound T) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧
      ∀ (p : Patch T) (M : Polygon p) (A : Set ℂ) (δ h : ℝ), h < 1/1000 →
      0 < δ → δ < h/200 → p.d < δ*p.R/100 → L ≤ δ*p.R →
      DependsOnFinset (retainedBad M A δ h) (collarSet p) ∧
      MeasurableSet (retainedBad M A δ h) ∧
      T.critMeasure.real (retainedBad M A δ h) ≤ C * (δ/h^2+h) := by
  have := FixedChart.prob T
  obtain ⟨C,L,hC,hL,hcost⟩ := FixedChart.collar_cost hc eq alt
  refine ⟨C,L,hC,hL,?_⟩
  intro p M A δ h hh hd hδ hm hl
  have hbound := (hcost p M.B.D A δ h hh hd hδ hm hl).2.2
  exact ⟨retainedBad_local hc M A δ hh,retainedBad_measurable hc M A δ hh,
    (measureReal_mono (retainedBad_sub M A δ h)).trans hbound⟩

end Collar
end
end FixedChart
