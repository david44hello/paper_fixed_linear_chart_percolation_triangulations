-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Base
public import FixedChart.Colors
public import FixedChart.Orders
public import FixedChart.Tight

@[expose] public section

/-! # Dyadic amplification by disjoint classes and a small one-arm probability
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation}

theorem double_moment (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    {k : ℕ} (hk : 0 < k) (hM : Moment T k) : Moment T (2*k) := by
  obtain ⟨C,hC,hM⟩ := hM
  let D : ℝ := 400^(2*(2*k)+1) * 2^(2*(2*k))
  have hD : 0 < D := by unfold D; positivity
  let δ := (1/2 : ℝ) / D
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨ρ,hρ,hs,hprob⟩ := choose_ratio rsw hδ
  obtain ⟨m,hm,χ,hgrid⟩ := Grid.exists_subdivision hρ hs
  let E := (400:ℝ)^(2*(2*k)+1) * (2 * (m : ℝ)^2)^(2*(2*k)) * (m : ℝ)^2 * C^2
  have he : 0 < E := by unfold E; positivity
  let r₀ := (1 + 100*T.dMax)/ρ
  have h0 : 0 < r₀ := div_pos (by have := T.dMax_pos; positivity) hρ
  refine radius_induction hc rsw _ (by omega) ⟨r₀,E,h0,he,?_⟩
  intro z hz
  let p := minimal z
  have hR : p.R = z.R := rfl
  have hp : p.d = T.dMax := rfl
  have hbig : 1 + 100*T.dMax < p.R*ρ := (div_lt_iff₀ hρ).mp hz
  have hrad : 100*p.d ≤ ρ*p.R := by rw [hp,mul_comm]; linarith
  have hlarge : 1 ≤ ρ*p.R := by rw [mul_comm]; linarith [T.dMax_pos]
  have hpos : 0 < p.R := by linarith
  obtain ⟨c,hd,hw,_,hb,_,hdisk⟩ := hgrid T p hrad
  have hdist (i) : ‖(c i).x - p.x‖ ≤ p.R/3 := by
    linarith [(hd i).2.2, mul_lt_mul_of_pos_right hs hpos]
  have hr (i) : (c i).R ≤ p.R/20 := by
    linarith [(hd i).2.1, mul_lt_mul_of_pos_right hs hpos]
  have hsep (i j) (hij : i ≠ j) (heq : χ i = χ j) :
      Disjoint (frozen (c i)) (frozen (c j)) := by
    refine Finset.disjoint_left.mpr fun v hvi hvj => ?_
    exact Set.disjoint_left.mp (hdisk i j hij heq)
      (show T.pos v ∈ Metric.closedBall (c i).x ((c i).R + 3*p.d) by
        rw [Metric.mem_closedBall, dist_eq_norm, ← (hd i).1]; exact (frozen_mem hc _ _).mp hvi)
      (by rw [Metric.mem_closedBall, dist_eq_norm, ← (hd j).1]; exact (frozen_mem hc _ _).mp hvj)
  have hbudget (i) : budget (c i) ≤ budget p := by
    rw [← hb]
    exact Finset.single_le_sum (fun j _ => budget_nonneg (c j)) (Finset.mem_univ i)
  have hstep := all_classes hc rsw hk p c χ (fun i => (hd i).1) hdist hr hw hsep hδ hC
    (fun i => hprob p (c i) hlarge (hd i).2.1) hbudget (fun i => hM (c i))
  have hcoef : D * δ = 1/2 := mul_div_cancel₀ _ hD.ne'
  rw [show (400:ℝ)^(2*(2*k)+1)*2^(2*(2*k))*δ = 1/2 from hcoef] at hstep
  exact ⟨m,c,fun i => by linarith [hr i],hb.le,
    (moment_minimal hc rsw z _).trans hstep⟩

theorem dyadic (hc : VertexCovered T) (rsw : AllScalesRSWStatement T) (cover : GoodCover T) :
    ∀ n : ℕ, Moment T (2^n) := by
  intro n
  induction n with
  | zero => simpa only [pow_zero] using base_moment hc rsw cover
  | succ n ih =>
    rw [pow_succ']
    exact double_moment hc rsw (by positivity) ih

/-- All conclusions under the good-cover construction, with the remaining
input from the geometry of the two fans stated separately. -/
theorem of_cover (hc : VertexCovered T) (rsw : AllScalesRSWStatement T)
    (bk : ReimerInequality T PeriodicTriangulation.halfParam)
    (hrim : ComponentRimsStatement T) (bessel : InfiniteVolumeBesselStatement T)
    (bulk : BulkTransportStatement T) (rig : RigidityStatement T) (sub : SubtractionStatement T)
    (charts : Charts T) (cover : GoodCover T) :
    Maximal T ∧ MeanSquare T ∧ FixedLimit T := by
  have hd := dyadic hc rsw cover
  have hf : Moment T 2 := by simpa using hd 1
  have ms := mean_square hc rsw hrim bessel rig (RingCount.tight hc rsw bk) hf
  exact ⟨maximal_of_dyadic hc rsw hd,ms,chart_of_meanSquare hc bulk rig sub charts ms⟩

end
end FixedChart
