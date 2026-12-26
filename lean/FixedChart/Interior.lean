-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.DrawnPaths
public import FixedChart.Contacts

@[expose] public section

/-! # Interior edges and boundary stubs of a clipped triangle graph
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Collar
variable {T : PeriodicTriangulation} {n : ℂ} {r s : ℝ}

theorem segment_pos {x y z : ℂ} (hz : z ∈ closedSeg x y)
    (hx : 0 < inner ℝ n x) (hy : 0 < inner ℝ n y) : 0 < inner ℝ n z := by
  obtain ⟨t,ht,ht',rfl⟩ := hz
  rw [← Complex.real_smul, ← Complex.real_smul, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]
  rcases ht.eq_or_lt with he | hl
  · subst t
    simpa only [sub_zero,one_mul,zero_mul,add_zero] using hx
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht') hx.le) (mul_pos hl hy)

theorem segment_rad {x y z : ℂ} (hz : z ∈ closedSeg x y)
    (hx : ‖x‖ < s) (hy : ‖y‖ < s) : ‖z‖ < s := by
  obtain ⟨t,ht,ht',rfl⟩ := hz
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ht,
    Real.norm_of_nonneg (sub_nonneg.mpr ht')]
  have he : (1-t)*s + t*s = s := by ring
  rcases ht.eq_or_lt with h | h
  · subst t; simpa
  · exact (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr ht'))
      (mul_lt_mul_of_pos_left hy h)).trans_eq he

theorem edge_inside (hi : regular T r) (u v : T.V) (h : coreEdge T n r s u v)
    (z : ℂ) (hz : z ∈ closedSeg (T.pos u) (T.pos v)) : inRect n r s z := by
  refine ⟨segment_pos hz h.2.1.1 h.2.2.1.1, ?_,
    segment_rad hz h.2.1.2.2 h.2.2.1.2.2⟩
  let I := ↥(closedSeg (T.pos u) (T.pos v))
  let f (q : I) := ‖q.val‖
  have : Nonempty I := ⟨⟨z,hz⟩⟩
  have hb : BddBelow (Set.range f) := ⟨0,by rintro _ ⟨q,rfl⟩; exact norm_nonneg _⟩
  have hl : r ≤ ⨅ q, f q := le_ciInf fun q => le_of_not_gt (fun hn => h.2.2.2 ⟨q.val,q.property,hn⟩)
  exact (lt_of_le_of_ne hl (hi.2 u v h.1).symm).trans_le (ciInf_le hb (⟨z,hz⟩ : I))

theorem port_finite (hc : VertexCovered T) (e : Port T) (he : validPort T n r s e) :
    e ∈ ports T s := by
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_product.mpr ⟨?_,?_⟩⟩
  · exact mem_keep hc (by linarith [he.1.2.2,T.dMax_pos])
  · apply mem_keep hc
    linarith [he.1.2.2, T.edge_dist_le_dMax he.2.1.symm,
      norm_le_norm_sub_add (T.pos e.2.2) (T.pos e.2.1)]

theorem stub_open (f : Cuts T n r s) (e : EndPoint T n r s) {z : ℂ} (hz : z ∈ stub e f) :
    z ∈ openSeg (T.pos e.val.2.1) (T.pos e.val.2.2) := by
  obtain ⟨u,hu,rfl⟩ := hz
  exact ⟨u,hu.1,hu.2.trans_lt (f e).stop,rfl⟩

theorem stub_no_vertex (hc : VertexCovered T) (f : Cuts T n r s) (e : EndPoint T n r s)
    (v : T.V) : T.pos v ∉ stub e f := by
  obtain ⟨t,j,hj⟩ := hc v
  exact fun h => T.vertex_not_mem_openSeg hj e.property.2.1 (stub_open f e h)

theorem stub_positive (f : Cuts T n r s) (e : EndPoint T n r s) (z : ℂ) (hz : z ∈ stub e f) :
    0 < inner ℝ n z := by
  obtain ⟨t,ht,ht',he⟩ := stub_open f e hz
  exact segment_pos ⟨t,ht.le,ht'.le,he⟩ e.property.1.1 e.property.2.2.1

theorem foot_unique (f : Cuts T n r s) (e : EndPoint T n r s) (he : e.val.1 = true)
    (z : ℂ) (hz : z ∈ openSeg (T.pos e.val.2.1) (T.pos e.val.2.2)) (hs : ‖z‖ = s) :
    z = foot e f := by
  apply contact_unique e.property.1.2.2 hz (foot_open f e) hs
  simpa only [foot,he,↓reduceIte] using (f e).radius

end Collar

end
end FixedChart
