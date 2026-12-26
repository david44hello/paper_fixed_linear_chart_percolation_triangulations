-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Clip
public import PercolationRSW.PlanarGeometry

@[expose] public section

/-! # Noncrossing stubs in the clipped half-annulus
Version 1. -/

set_option autoImplicit false

open PercolationRSW

namespace FixedChart
noncomputable section
namespace Collar

variable {T : PeriodicTriangulation} {n : ℂ} {r s : ℝ}

/-- Two first exits along the same directed segment cannot occur
at different times. -/
private theorem stop_le_stop {x y : ℂ} {b c : Bool}
    (p : Stop x y r s b) (q : Stop x y r s c) : p.t ≤ q.t := by
  apply le_of_not_gt
  intro h
  have hq := p.before q.t ⟨q.start.le, h⟩
  rw [q.radius] at hq
  split at hq
  · exact (lt_irrefl s) hq.2
  · exact (lt_irrefl r) hq.1

/-- The first exit determines which clipping circle is reached. -/
private theorem stop_same_side {x y : ℂ} {b c : Bool}
    (hrs : r < s) (p : Stop x y r s b) (q : Stop x y r s c) :
    b = c := by
  have ht := le_antisymm (stop_le_stop p q) (stop_le_stop q p)
  have hr := p.radius
  rw [ht, q.radius] at hr
  cases b <;> cases c
  · rfl
  · exact (hrs.ne hr.symm).elim
  · exact (hrs.ne hr).elim
  · rfl

/-- Every point strictly inside the inner circle occurs strictly
after the first exit, including when the stub contains its stop. -/
private theorem stop_before_dip {x y : ℂ} {b : Bool}
    (hrs : r < s) (p : Stop x y r s b) {t : ℝ}
    (ht : 0 ≤ t) (hd : ‖line x y t‖ < r) : p.t < t := by
  refine lt_of_le_of_ne (le_of_not_gt ?_) ?_
  · intro h
    exact (not_lt_of_ge (p.before t ⟨ht, h⟩).1.le) hd
  · intro h
    rw [← h, p.radius] at hd
    split at hd
    · exact (not_lt_of_ge hrs.le) hd
    · exact (lt_irrefl r) hd

/-- A port whose far vertex is inside the outer circle must
come from an edge dipping into the inner circle. -/
private theorem port_dip (e : EndPoint T n r s)
    (hv : ‖T.pos e.val.2.2‖ < s) :
    dips T r e.val.2.1 e.val.2.2 := by
  have h := e.property.2.2.2
  split at h
  · exact ((not_lt_of_ge hv.le) h).elim
  · exact h

private theorem dip_reverse {u v : T.V} (h : dips T r u v) :
    dips T r v u := by
  obtain ⟨z, ⟨t, ht, ht', he⟩, hz⟩ := h
  refine ⟨z, ⟨1 - t, sub_nonneg.mpr ht', sub_le_self _ ht, ?_⟩, hz⟩
  exact he.trans (line_flip (T.pos v) (T.pos u) t)

/-- Both ends of a stub lie strictly before the far vertex, and
the starting vertex is excluded. -/
private theorem stub_mem_openSeg {e : EndPoint T n r s}
    {f : Cuts T n r s} {z : ℂ} (hz : z ∈ stub e f) :
    z ∈ openSeg (T.pos e.val.2.1) (T.pos e.val.2.2) := by
  obtain ⟨t, ht, he⟩ := hz
  exact ⟨t, ht.1, ht.2.trans_lt (f e).stop, he.symm⟩

/-- Planarity reduces a common point of two open edges to the
two possible orientations of a single edge. -/
private theorem edge_of_common_point {a b u v : T.V} {z : ℂ}
    (hab : T.G.Adj a b) (huv : T.G.Adj u v)
    (hz : z ∈ openSeg (T.pos a) (T.pos b))
    (hz' : z ∈ openSeg (T.pos u) (T.pos v)) :
    (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
  have he : s(a, b) = s(u, v) := by
    by_contra hne
    exact Set.disjoint_left.mp (T.edges_planar hab huv hne) hz hz'
  exact Sym2.eq_iff.mp he

theorem stubs_disjoint {T : PeriodicTriangulation} {n : ℂ} {r s : ℝ}
    (hgap : r + 4*T.dMax < s) (f : Cuts T n r s) :
    Pairwise fun e e' => Disjoint (stub e f) (stub e' f) := by
  have hrs : r < s := by linarith only [hgap, T.dMax_pos]
  intro e e' hne
  apply Set.disjoint_left.mpr
  intro z hz hz'
  rcases edge_of_common_point e.property.2.1 e'.property.2.1
      (stub_mem_openSeg hz) (stub_mem_openSeg hz') with
      ⟨hu, hv⟩ | ⟨hu, hv⟩
  · -- The same directed edge has a unique first exit.
    have p : Stop (T.pos e'.val.2.1) (T.pos e'.val.2.2) r s e.val.1 := by
      rw [← hu, ← hv]
      exact f e
    exact hne (Subtype.ext
      (Prod.ext (stop_same_side hrs p (f e')) (Prod.ext hu hv)))
  · -- Opposite directed ports have a strict dip between their stops.
    have hfar : ‖T.pos e.val.2.2‖ < s := by
      rw [hv]
      exact e'.property.1.2.2
    obtain ⟨w, ⟨t, ht0, ht1, hw⟩, hd⟩ := port_dip e hfar
    have hd₁ : ‖line (T.pos e.val.2.1) (T.pos e.val.2.2) t‖ < r := by
      rw [hw] at hd
      exact hd
    have hd₂ : ‖line (T.pos e'.val.2.1) (T.pos e'.val.2.2) (1 - t)‖ < r := by
      rw [← hv, ← hu, line_flip, sub_sub_cancel]
      exact hd₁
    obtain ⟨a, ha, haz⟩ := hz
    obtain ⟨b, hb, hbz⟩ := hz'
    have ha' : a < t :=
      ha.2.trans_lt (stop_before_dip hrs (f e) ht0 hd₁)
    have hb' : b < 1 - t :=
      hb.2.trans_lt (stop_before_dip hrs (f e') (sub_nonneg.mpr ht1) hd₂)
    have hxy : T.pos e.val.2.1 ≠ T.pos e.val.2.2 :=
      fun h => e.property.2.1.ne (T.pos_injective h)
    rw [← hv, ← hu, line_flip] at hbz
    have heq : a = 1 - b := line_inj hxy (haz.trans hbz.symm)
    linarith only [ha', hb', heq]

theorem stub_no_edge {T : PeriodicTriangulation} {n : ℂ} {r s : ℝ}
    (f : Cuts T n r s) (e : EndPoint T n r s) (u v : T.V)
    (h : coreEdge T n r s u v) :
    Disjoint (stub e f) (openSeg (T.pos u) (T.pos v)) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  rcases edge_of_common_point e.property.2.1 h.1
      (stub_mem_openSeg hz) hz' with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.2.2.2 (port_dip e h.2.2.1.2.2)
  · exact h.2.2.2 (dip_reverse (port_dip e h.2.1.2.2))

end Collar
end
end FixedChart
