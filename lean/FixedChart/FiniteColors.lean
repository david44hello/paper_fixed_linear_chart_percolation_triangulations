-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Rectangle

@[expose] public section

/-! # The restriction to finitely many original and cut colors
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Collar
open ProbabilityTheory

variable {T : PeriodicTriangulation} {n : ℂ} {r s : ℝ}

theorem mem_keep (hc : VertexCovered T) {v : T.V} (h : ‖T.pos v‖ ≤ s + T.dMax) :
    v ∈ keep T s := by
  obtain ⟨t,j,hj⟩ := hc v
  exact T.mem_ballVertsFinset_of_triVert _ _ hj (by simpa)

theorem Strip.mem_keep (w : Strip T n r s) (hc : VertexCovered T)
    {v : T.V} (hv : v ∈ w.path.support) : v ∈ keep T s :=
  Collar.mem_keep hc (by linarith [(w.inside _ hv).2.2,T.dMax_pos])

theorem Strip.mem_ports (w : Strip T n r s) (hc : VertexCovered T) (b : Bool) :
    w.port b ∈ ports T s := by
  have haux {v u : T.V} (hv : v ∈ w.path.support) (he : T.G.Adj v u) :
      u ∈ keep T s := by
    apply Collar.mem_keep hc
    have h := norm_le_norm_sub_add (T.pos u) (T.pos v)
    linarith [T.edge_dist_le_dMax he.symm,(w.inside _ hv).2.2]
  cases b
  · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr
      ⟨w.mem_keep hc w.path.start_mem_support,haux w.path.start_mem_support w.enter.1⟩⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr
      ⟨w.mem_keep hc w.path.end_mem_support,haux w.path.end_mem_support w.leave.1⟩⟩

def finiteCut (T : PeriodicTriangulation) (n : ℂ) (r s : ℝ) (word : Fin 3 → Bool) :=
  paint T s ⁻¹' cutEvent T n r s word

theorem cut_marginal (hc : VertexCovered T) (n : ℂ) (r s : ℝ) (w : Fin 3 → Bool) :
    (T.critMeasure.prod (freshColors (Port T))).real (cutEvent T n r s w) =
      (coinLaw T s).real (finiteCut T n r s w) := by
  let U := keep T s
  let V := ports T s
  let F : ((T.V → Bool) × (Port T → Bool)) → Samples T s := Prod.map U.restrict V.restrict
  have hmap : Measure.map F (T.critMeasure.prod (freshColors (Port T))) = coinLaw T s := by
    unfold F
    rw [← Measure.map_prod_map _ _ (Finset.measurable_restrict U) (Finset.measurable_restrict V)]
    unfold PeriodicTriangulation.critMeasure PeriodicTriangulation.percMeasure freshColors
    rw [Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
    rfl
  have hm : Measurable F := (Finset.measurable_restrict U).prodMap (Finset.measurable_restrict V)
  have hpre : cutEvent T n r s w = F ⁻¹' finiteCut T n r s w := by
    ext ω
    have hv (q : Strip T n r s) (v) (h : v ∈ q.path.support) :
        (paint T s (F ω)).1 v = ω.1 v := by
      simp [paint,F,U,extendFalse,q.mem_keep hc h,Finset.restrict]
    have hp (q : Strip T n r s) (b) :
        (paint T s (F ω)).2 (q.port b) = ω.2 (q.port b) := by
      simp [paint,F,V,extendFalse,q.mem_ports hc b,Finset.restrict]
    constructor
    · rintro ⟨q,hd,ho,hc',hp'⟩
      exact ⟨q,hd,ho,fun i v h => (hv (q i) v h).trans (hc' i v h),
        fun i b => (hp (q i) b).trans (hp' i b)⟩
    · rintro ⟨q,hd,ho,hc',hp'⟩
      exact ⟨q,hd,ho,fun i v h => (hv (q i) v h).symm.trans (hc' i v h),
        fun i b => (hp (q i) b).symm.trans (hp' i b)⟩
  rw [hpre, ← hmap, Measure.real, Measure.real, Measure.map_apply hm MeasurableSet.of_discrete]

end Collar

end
end FixedChart
