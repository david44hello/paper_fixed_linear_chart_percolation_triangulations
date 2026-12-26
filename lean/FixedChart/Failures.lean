-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Collar
public import FixedChart.Finite

@[expose] public section

/-! # Actual three-path events in the outer collar
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Collar
variable {T : PeriodicTriangulation}

/-- Three disjoint monochromatic paths. Their colors need not agree,
and no ordering convention is imposed. -/
def triple (T : PeriodicTriangulation) (U : Set T.V) (a : ℂ) (r s : ℝ) :
    Set (T.V → Bool) :=
  {ω | ∃ S : Fin 3 → Set T.V, Pairwise (fun i j => Disjoint (S i) (S j)) ∧
    ∀ i, ∃ (v w : T.V) (q : T.G.Walk v w) (b : Bool),
      ‖T.pos v - a‖ < r ∧ s ≤ ‖T.pos w - a‖ ∧
      ∀ u ∈ q.support, u ∈ S i ∧ u ∈ U ∧ ω u = b}

/-- On a disk tangent at y, hence inside its inward open half-plane. -/
def tangent (T : PeriodicTriangulation) (x : ℂ) (r s : ℝ) (y : ℂ) :=
  triple T {v | ‖T.pos v - x‖ < ‖y - x‖} y r s

def TangentBound (T : PeriodicTriangulation) : Prop :=
  ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ ∀ x y : ℂ, ∀ r s : ℝ, L ≤ r → 4*r ≤ s →
    T.critMeasure.real (tangent T x r s y) ≤ C * (r/s)^2

def collarSet (p : Patch T) : Finset T.V :=
  (frozen p).filter (fun v => p.R/3 < ‖T.pos v - p.x‖)

def shell (p : Patch T) : Set T.V :=
  {v | p.R/3 < ‖T.pos v - p.x‖ ∧ ‖T.pos v - p.x‖ ≤ p.R + 2*p.d}

/-- Use the whole shell, so failure dominates failure inside any of
the deterministic polygonal disks. Each endpoint has one edge of slack. -/
def failure (p : Patch T) (u s : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ a, p.R - 2*p.d ≤ ‖a - p.x‖ ∧ ‖a - p.x‖ ≤ p.R + 2*p.d ∧
    ω ∈ triple T (shell p) a (10*u*p.R + 2*p.d) (s-p.d)}

def bad (p : Patch T) (δ h : ℝ) :=
  failure p δ (h*p.R) ∪ failure p h (p.R/4)

theorem failure_local (hc : VertexCovered T) (p : Patch T) (u s : ℝ) :
    DependsOnFinset (failure p u s) (collarSet p) := by
  have hdir (ω η : T.V → Bool) (he : ∀ v ∈ collarSet p, ω v = η v)
      (hw : ω ∈ failure p u s) : η ∈ failure p u s := by
    obtain ⟨a,hl,hr,S,hS,h⟩ := hw
    refine ⟨a,hl,hr,S,hS,fun i => ?_⟩
    obtain ⟨v,w,q,b,hv,hw,hq⟩ := h i
    refine ⟨v,w,q,b,hv,hw,fun z hz => ?_⟩
    obtain ⟨ht,hu,hcol⟩ := hq z hz
    refine ⟨ht,hu,(he z (Finset.mem_filter.mpr ⟨(frozen_mem hc p z).mpr ?_,hu.1⟩)).symm.trans hcol⟩
    linarith [hu.2, p.edges, T.dMax_pos]
  exact fun ω η he => ⟨hdir ω η he,hdir η ω (fun v hv => (he v hv).symm)⟩

theorem bad_local (hc : VertexCovered T) (p : Patch T) (δ h : ℝ) :
    DependsOnFinset (bad p δ h) (collarSet p) :=
  fun ω η he => or_congr (failure_local hc p _ _ ω η he) (failure_local hc p _ _ ω η he)

theorem failure_witness (p : Patch T) (u s : ℝ)
    (hd : p.d < u*p.R/100) (hs : 6*u*p.R < s) :
    Witnessed p.x p.R p.d u (failure p u s) (tangent T p.x (14*u*p.R) (s/2)) := by
  rintro ω ⟨a,hl,hr,S,hS,h⟩
  refine ⟨a,hl,hr,fun y hy hay => ⟨S,hS,fun i => ?_⟩⟩
  obtain ⟨v,w,q,b,hv,hw,hq⟩ := h i
  refine ⟨v,w,q,b,?_,?_,fun z hz => ?_⟩
  · have htri := dist_triangle (T.pos v) a y
    simp only [dist_eq_norm] at htri
    linarith [p.edges, T.dMax_pos]
  · have htri := dist_triangle (T.pos w) y a
    rw [dist_comm y a] at htri
    simp only [dist_eq_norm] at htri
    linarith [p.edges, T.dMax_pos]
  · obtain ⟨ht,hu,hcol⟩ := hq z hz
    refine ⟨ht,?_,hcol⟩
    change ‖T.pos z - p.x‖ < ‖y - p.x‖
    rw [mesh_on_circle hy]
    linarith [hu.2, p.edges, T.dMax_pos]

theorem bad_bound (bound : TangentBound T) :
    ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ ∀ (p : Patch T) (δ h : ℝ), h < 1/1000 →
      0 < δ → δ < h/200 → p.d < δ*p.R/100 → L ≤ δ*p.R →
      T.critMeasure.real (bad p δ h) ≤ C * (δ/h^2+h) := by
  have := FixedChart.prob T
  obtain ⟨C,L,hC,hL,H⟩ := bound
  refine ⟨125440*C,L,by positivity,hL,?_⟩
  intro p δ h hh hδ hδh hd hl
  have hR : 0 < p.R := by linarith [T.dMax_pos,p.edges,p.size]
  have h₁ := mul_lt_mul_of_pos_right hδh hR
  have h₂ := mul_lt_mul_of_pos_right hh hR
  have h₃ := mul_pos hδ hR
  have hw := failure_witness p h (p.R/4) (by linarith) (by linarith)
  rw [show p.R/4/2 = p.R/8 by ring] at hw
  exact collar_probability T.critMeasure (tangent T p.x) hh hδ hδh hd hC.le
    (failure_witness p δ (h*p.R) hd (by linarith)) hw
    (fun y _ => H _ _ _ _ (by linarith) (by linarith))
    (fun y _ => H _ _ _ _ (by linarith) (by linarith))

end Collar

end
end FixedChart
