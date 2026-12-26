-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Rectangle

@[expose] public section

/-! # Discarding cut endpoints preserves the outer contact order
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Collar
variable {T : PeriodicTriangulation} {n : ℂ} {r s : ℝ}

/-- Start at the last vertex inside the smaller cutoff, keeping the
outer endpoint. Erasing loops, if desired, only removes vertices. -/
theorem suffix {a b : T.V} (q : T.G.Walk a b) {R : ℝ}
    (h : ∃ v ∈ q.support, ‖T.pos v‖ < R) :
    ∃ (u : T.V) (p : T.G.Walk u b), ‖T.pos u‖ < R ∧
      ∀ v ∈ p.support, v ∈ q.support ∧ (v = u ∨ R ≤ ‖T.pos v‖) := by
  induction q with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at h
    obtain ⟨v, rfl, hv⟩ := h
    exact ⟨_, .nil, hv, by simp⟩
  | @cons a u b e q ih =>
    by_cases ht : ∃ v ∈ q.support, ‖T.pos v‖ < R
    · obtain ⟨x,p,hx,hp⟩ := ih ht
      exact ⟨x,p,hx,fun v hv => ⟨List.mem_cons_of_mem _ (hp v hv).1,(hp v hv).2⟩⟩
    · obtain ⟨v,hv,hr⟩ := h
      rcases List.mem_cons.mp hv with rfl | hv
      · refine ⟨_,.cons e q,hr,fun y hy => ⟨hy,?_⟩⟩
        exact (List.mem_cons.mp hy).imp_right (fun hm => le_of_not_gt (fun h => ht ⟨y,hm,h⟩))
      · exact (ht ⟨v,hv,hr⟩).elim

theorem Strip.first_near (w : Strip T n r s) (hr : T.dMax < r) :
    ‖T.pos w.a‖ < 2*r := by
  obtain ⟨adj,_,z,⟨t,ht,ht',hz⟩,hn⟩ := w.enter
  have hd : ‖T.pos w.a - z‖ ≤ T.dMax := by
    rw [show T.pos w.a - z = (t : ℂ) * (T.pos w.a - T.pos w.left) by
      rw [hz,Complex.ofReal_sub,Complex.ofReal_one]; ring,
      norm_mul,Complex.norm_real,Real.norm_of_nonneg ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans (T.edge_dist_le_dMax adj)
  have h := norm_add_le (T.pos w.a - z) z
  rw [sub_add_cancel] at h
  linarith

theorem Strip.to_arm (w : Strip T n r s) (hr : T.dMax < r) :
    ∃ u : Arm T n (2*r) s, u.contact = w.contact ∧ u.path.support ⊆ w.path.support := by
  obtain ⟨v,q,hv,hq⟩ := suffix w.path ⟨w.a,w.path.start_mem_support,w.first_near hr⟩
  have hi (y) (hy : y ∈ q.support) :
      positive T n y ∧ ‖T.pos y‖ < s ∧ (y = v ∨ 2*r ≤ ‖T.pos y‖) := by
    obtain ⟨a,_,c⟩ := w.inside y (hq y hy).1
    exact ⟨a,c,(hq y hy).2⟩
  exact ⟨⟨v,w.b,q,hv,hi,w.right,w.leave,w.contact,w.contact_mem,w.contact_norm⟩,
    rfl,fun y hy => (hq y hy).1⟩

theorem discard (T : PeriodicTriangulation) (n : ℂ) (r s : ℝ) (hr : T.dMax < r) :
    cutEvent T n r s word3BWB ⊆ alternating T n (2*r) s ×ˢ Set.univ := by
  rintro ω ⟨w,hd,ho,hc,_⟩
  choose a he hs using fun i => (w i).to_arm hr
  refine ⟨⟨a,?_,?_,fun i v hv => hc i v (hs i hv)⟩,Set.mem_univ _⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun v h₁ h₂ => Set.disjoint_left.mp (hd hij) (hs i h₁) (hs j h₂)
  · simp only [he]
    exact ho

theorem alternate_prob (T : PeriodicTriangulation) (n : ℂ) (r s : ℝ) (hr : T.dMax < r) :
    (T.critMeasure.prod (freshColors (Port T))).real (cutEvent T n r s word3BWB) ≤
      T.critMeasure.real (alternating T n (2*r) s) := by
  have := FixedChart.prob T
  refine (measureReal_mono (discard T n r s hr) (measure_ne_top _ _)).trans_eq ?_
  rw [Measure.real, Measure.prod_prod, measure_univ, mul_one]
  rfl

theorem regular_between (T : PeriodicTriangulation) {u v : ℝ} (hu : u < v) :
    ∃ r ∈ Set.Ioo u v, regular T r := by
  let d (e : T.V × T.V) := ⨅ z : ↥(closedSeg (T.pos e.1) (T.pos e.2)), ‖z.val‖
  have hc := (Set.countable_range fun v : T.V => ‖T.pos v‖).union (Set.countable_range d)
  have hn : ¬ Set.Ioo u v ⊆ Set.range (fun v : T.V => ‖T.pos v‖) ∪ Set.range d := by
    intro h
    have hz := (hc.mono h).measure_zero (volume : Measure ℝ)
    exact (isOpen_Ioo.measure_pos volume (Set.nonempty_Ioo.mpr hu)).ne' hz
  obtain ⟨r,hr,h⟩ := Set.not_subset.mp hn
  exact ⟨r,hr,fun z he => h (Or.inl ⟨z,he⟩),fun z w _ he => h (Or.inr ⟨(z,w),he⟩)⟩
end Collar

end
end FixedChart
