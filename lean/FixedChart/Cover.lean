-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Caps
public import FixedChart.Amplify

@[expose] public section

/-! # From the two geometric estimates to all positive moments and the fixed chart
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open RingCount Collar
variable {T : PeriodicTriangulation}

private theorem small_scales {C ε : ℝ} (hC : 0 < C) (he : 0 < ε) :
    ∃ δ h : ℝ, 0 < δ ∧ δ < h/200 ∧ h < 1/1000 ∧ C * (δ/h^2 + h) ≤ ε := by
  let h := min (1/2000) (ε/(2*C))
  have hh : 0 < h := by unfold h; positivity
  have hu : h ≤ 1/2000 := min_le_left _ _
  have hs : h ≤ ε/(2*C) := min_le_right _ _
  refine ⟨h^3,h,by positivity,?_,by linarith,?_⟩
  · have h2 : h^2 < 1/200 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right h2 hh]
  · rw [show h^3/h^2 = h by field_simp]
    linarith [(le_div_iff₀ (by positivity : 0 < 2*C)).mp hs]

theorem cover_of_fans (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (bk : ReimerInequality T PeriodicTriangulation.halfParam)
    (bound : TangentBound T) (fans : TwoFans T) : GoodCover T := by
  have := FixedChart.prob T
  intro ε he
  obtain ⟨C,L,hC,hL,hbad⟩ := bad_bound bound
  have he' := half_pos he
  obtain ⟨δ,h,hδ,hδh,hh,hs⟩ := small_scales hC he'
  obtain ⟨Δ,slot,_,hinj⟩ := degree_slots T
  obtain ⟨K,r,hr,hsmall⟩ := count_small rsw bk Δ he'
  obtain ⟨M,t,ht,hfans⟩ := fans δ h hδ hδh hh
  let R := max (max r t) ((100*T.dMax + L)/δ)
  refine ⟨K,M,R,hr.trans_le ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro p hd hp
  obtain ⟨hmin,hmin'⟩ := max_lt_iff.mp hp
  obtain ⟨hr',ht'⟩ := max_lt_iff.mp hmin
  have hbig := (div_lt_iff₀ hδ).mp hmin'
  have hd' : p.d < δ*p.R/100 := by rw [hd]; linarith
  have hL' : L ≤ δ*p.R := by linarith [T.dMax_pos]
  obtain ⟨n,hn,D,hD⟩ := hfans p hd ht'
  let A := bad p δ h ∪ {ω | K < count Δ p ω}
  refine ⟨A,collarSet p,n,fun i => (D i).total,hn,fun v hv => (Finset.mem_filter.mp hv).2,
    ?_,?_,?_,fun i => (D i).mean_total.1,fun i ω => cap_nonneg _ _ _ _,
    fun i => (D i).mean_total.2⟩
  · intro ω ξ hag
    have heq : count Δ p ω = count Δ p ξ := by
      apply count_eq_on_ring
      intro v hv
      obtain ⟨hi,ho⟩ := (ring_mem hc p v).mp hv
      exact hag v (Finset.mem_filter.mpr ⟨(frozen_mem hc p v).mpr
        (by linarith [radius_pos p,p.edges,T.dMax_pos]),by linarith [radius_pos p]⟩)
    exact or_congr (bad_local hc p δ h ω ξ hag) (by simp only [Set.mem_ofPred_eq,heq])
  · apply (measureReal_union_le _ _).trans
    exact (add_le_add ((hbad p δ h hh hδ hδh hd' hL').trans hs)
      (hsmall p hr'.le)).trans_eq (add_halves ε)
  · intro ω hω
    exact represents_of_recovery hc hinj (hD ω (fun h => hω (Or.inl h)))
      (le_of_not_gt fun h => hω (Or.inr h))

/-- Theorems 2.1 and 1.1 and Proposition 6.1 reduced to two statements of
this paper, the tangent-disk estimate and geometric recovery by two fans. -/
theorem of_geometric_estimates (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (bk : ReimerInequality T PeriodicTriangulation.halfParam)
    (hrim : ComponentRimsStatement T) (bessel : InfiniteVolumeBesselStatement T)
    (bulk : BulkTransportStatement T) (rig : RigidityStatement T) (sub : SubtractionStatement T)
    (charts : Charts T) (bound : TangentBound T) (fans : TwoFans T) :
    Maximal T ∧ MeanSquare T ∧ FixedLimit T :=
  of_cover hc rsw bk hrim bessel bulk rig sub charts (cover_of_fans hc rsw bk bound fans)

end
end FixedChart
