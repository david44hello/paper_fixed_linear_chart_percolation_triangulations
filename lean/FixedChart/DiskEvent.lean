-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Failures
public import FixedChart.Cut

@[expose] public section

/-! # The trimmed witnesses in the two collar annuli
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Collar
variable {T : PeriodicTriangulation} {p : Patch T}

/-- Centers may be restricted to the boundary vertices or taken along
the whole boundary. Each arm uses only vertices of the disk in the
annulus, allowing one edge of slack at each end. -/
def trimmed (D : FixedChart.Disk p) (A : Set ℂ) (u s : ℝ) :=
  {ω : T.V → Bool | ∃ a ∈ A, p.R - 2*p.d ≤ ‖a - p.x‖ ∧ ‖a - p.x‖ ≤ p.R + 2*p.d ∧
    ∃ S : Fin 3 → Set T.V, Pairwise (fun i j => Disjoint (S i) (S j)) ∧
      ∀ i, ∃ (v w : T.V) (q : T.G.Walk v w) (b : Bool),
        ‖T.pos v - a‖ ≤ 10*u*p.R + p.d ∧ s-p.d ≤ ‖T.pos w - a‖ ∧
        ∀ z ∈ q.support, z ∈ S i ∧ z ∈ D.inside ∪ D.boundary ∧
          10*u*p.R-p.d ≤ ‖T.pos z - a‖ ∧ ‖T.pos z - a‖ ≤ s+p.d ∧ ω z = b}

def diskBad (D : FixedChart.Disk p) (A : Set ℂ) (δ h : ℝ) :=
  trimmed D A δ (h*p.R) ∪ trimmed D A h (p.R/4)

theorem in_collar {a : ℂ} {z : T.V} (D : FixedChart.Disk p)
    (ha : p.R - 2*p.d ≤ ‖a - p.x‖) (hz : z ∈ D.inside ∪ D.boundary)
    {s : ℝ} (hs : s ≤ p.R/4) (ht : ‖T.pos z - a‖ ≤ s+p.d) : z ∈ shell p := by
  have htri := dist_triangle a (T.pos z) p.x
  rw [dist_comm a (T.pos z)] at htri
  simp only [dist_eq_norm] at htri
  exact ⟨by linarith only [ha,hs,ht,htri,p.size,p.edges,T.dMax_pos],D.outer z hz⟩

theorem trimmed_sub (D : FixedChart.Disk p) (A : Set ℂ) (u : ℝ)
    {s : ℝ} (hs : s ≤ p.R/4) : trimmed D A u s ⊆ failure p u s := by
  rintro ω ⟨a,_,ha,ho,S,hS,h⟩
  refine ⟨a,ha,ho,S,hS,fun i => ?_⟩
  obtain ⟨v,w,q,b,hv,hw,hq⟩ := h i
  refine ⟨v,w,q,b,by linarith only [hv,p.edges,T.dMax_pos],hw,?_⟩
  intro z hz
  obtain ⟨h₁,h₂,_,h₃,h₄⟩ := hq z hz
  exact ⟨h₁,in_collar D ha h₂ hs h₃,h₄⟩

theorem trimmed_local (hc : VertexCovered T) (D : FixedChart.Disk p)
    (A : Set ℂ) (u : ℝ) {s : ℝ} (hs : s ≤ p.R/4) :
    DependsOnFinset (trimmed D A u s) (collarSet p) := by
  have transfer (ω η : T.V → Bool) (he : ∀ z ∈ collarSet p, ω z = η z)
      (hw : ω ∈ trimmed D A u s) : η ∈ trimmed D A u s := by
    obtain ⟨a,hm,ha,ho,S,hS,h⟩ := hw
    refine ⟨a,hm,ha,ho,S,hS,fun i => ?_⟩
    obtain ⟨v,w,q,b,hv,hw,hq⟩ := h i
    refine ⟨v,w,q,b,hv,hw,?_⟩
    intro z hz
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hq z hz
    have hsh := in_collar D ha h₂ hs h₄
    have hc' : z ∈ collarSet p := Finset.mem_filter.mpr
      ⟨(frozen_mem hc p z).mpr (by linarith [hsh.2,p.edges,T.dMax_pos]),hsh.1⟩
    exact ⟨h₁,h₂,h₃,h₄,(he z hc').symm.trans h₅⟩
  exact fun ω η he => ⟨transfer ω η he,transfer η ω (fun v hv => (he v hv).symm)⟩

theorem diskBad_sub (D : FixedChart.Disk p) (A : Set ℂ) (δ : ℝ) {h : ℝ}
    (hh : h < 1/1000) : diskBad D A δ h ⊆ bad p δ h :=
  Set.union_subset_union (trimmed_sub D A _ (by
    linarith [mul_lt_mul_of_pos_right hh (RingCount.radius_pos p),RingCount.radius_pos p]))
    (trimmed_sub D A _ le_rfl)

theorem diskBad_local (hc : VertexCovered T) (D : FixedChart.Disk p) (A : Set ℂ)
    (δ : ℝ) {h : ℝ} (hh : h < 1/1000) :
    DependsOnFinset (diskBad D A δ h) (collarSet p) := by
  have hs : h*p.R ≤ p.R/4 := by
    linarith [mul_lt_mul_of_pos_right hh (RingCount.radius_pos p),RingCount.radius_pos p]
  intro ω η he
  exact or_congr (trimmed_local hc D A δ hs ω η he) (trimmed_local hc D A h le_rfl ω η he)

end Collar
end
end FixedChart
