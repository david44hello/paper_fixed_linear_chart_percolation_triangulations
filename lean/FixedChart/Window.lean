-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Detour

@[expose] public section

/-! # Short boundary returns and first contact
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open SimpleGraph
open _root_.FixedChart.Count

variable {T : PeriodicTriangulation} {p : Patch T} {D : FixedChart.Disk p}
  {P : List T.V} {g : Excursion D P} {η ω : T.V → Bool} {c : Bool} {l : T.Label}
  {a b u z : T.V} {δ h d : ℝ}

structure Good (D : FixedChart.Disk p) (ω η : T.V → Bool) (δ h : ℝ) : Prop where
  extension : Extends p ω η
  small : h < 1/1000
  fine : 0 < δ
  gap : δ < h/200
  mesh : p.d < δ*p.R/100
  clean : ω ∉ Collar.diskBad D (T.pos '' D.boundary) δ h

theorem Good.pos (H : Good D ω η δ h) : 0 < h := by linarith [H.fine,H.gap]

theorem Good.arm_scale (H : Good D ω η δ h) : 11 * δ * p.R < h * p.R :=
  mul_lt_mul_of_pos_right (by linarith [H.gap,H.pos]) (RingCount.radius_pos p)

theorem Good.second_scale (H : Good D ω η δ h) : h * p.R < p.R/4 := by
  linarith [mul_lt_mul_of_pos_right H.small (RingCount.radius_pos p),RingCount.radius_pos p]

theorem Good.mesh_small (H : Good D ω η δ h) : p.d < h*p.R/100 := by
  linarith [H.mesh,H.arm_scale,mul_pos H.fine (RingCount.radius_pos p)]

theorem near_avoids_core {a : T.V} (ha : a ∈ D.boundary) (hh : h < 1/1000)
    {v : T.V} (hv : ‖T.pos v - T.pos a‖ < 2*h*p.R) : p.R/3 < ‖T.pos v - p.x‖ := by
  have htri := dist_triangle (T.pos a) (T.pos v) p.x
  rw [dist_comm (T.pos a) (T.pos v)] at htri
  simp only [dist_eq_norm] at htri
  linarith [D.beyond ha,mul_lt_mul_of_pos_right hh (RingCount.radius_pos p),RingCount.radius_pos p]

/-- The interval that can carry white vertices on the return route. -/
structure Window (R : RightSide g) (w : T.G.Walk a u) (d : ℝ) : Prop where
  region : supported T R.cells w.support
  boundary : ∀ v ∈ w.support, v ∈ D.boundary
  near : ∀ v ∈ w.support, ‖T.pos v - T.pos a‖ ≤ d

theorem traversed_mem {x y : T.V} {L : List T.V} (h : traversed L x y) : x ∈ L ∧ y ∈ L :=
  h.elim step_mem (fun h => (step_mem h).symm)

theorem Window.misses {R : RightSide g} {w : T.G.Walk a u} (hw : Window R w d)
    (hg : Deep g) {x y : T.V} (h : traversed g.w.support x y) :
    ¬ traversed w.support x y := by
  intro ht
  obtain ⟨hx,hy⟩ := traversed_mem ht
  have H (z) (hz : z ∈ w.support) (hi : z ∈ D.inside) :=
    Set.disjoint_left.mp D.disjoint hi (hw.boundary z hz)
  rcases h with h|h
  · exact (g.step_inside hg h).elim (H _ hx) (H _ hy)
  · exact (g.step_inside hg h).elim (H _ hy) (H _ hx)

theorem Window.short_return {R : RightSide g} {w : T.G.Walk g.a g.b} (hw : Window R w d)
    (hg : Deep g) (η : T.V → Bool) (c : Bool) : ShortReturn R η c g.w w d :=
  ⟨hw.region,fun _ _ h => hw.misses hg h,fun v hv _ => ⟨hw.boundary v hv,hw.near v hv⟩⟩

/-- Concatenating a possibly overlapping boundary interval and black
connection does not require that their union form a simple path. -/
theorem Window.extend {R : RightSide g} {w : T.G.Walk a u} (hw : Window R w d)
    (hg : Deep g) {q : T.G.Walk a z} {π : T.G.Walk u z}
    (hf : Follows g q) (hπ : supported T R.cells π.support)
    (hc : ∀ v ∈ π.support, η v = c) (hm : ∀ v ∈ q.support, v ∈ π.support → v = z) :
    ShortReturn R η c q (w.append π) d := by
  refine ⟨supported_append hw.region hπ,?_,?_⟩
  · intro x y h he
    have hw' := hw.misses hg (hf _ _ h)
    have hp' := exclusive_short hm h
    unfold traversed at he
    rw [usesStep_append_iff,usesStep_append_iff] at he
    exact he.elim (Or.rec (fun h => hw' (Or.inl h)) (fun h => hp' (Or.inl h)))
      (Or.rec (fun h => hw' (Or.inr h)) (fun h => hp' (Or.inr h)))
  · intro x hx he
    rw [Walk.mem_support_append_iff] at hx
    have hv := hx.resolve_right (fun h => he (hc _ h))
    exact ⟨hw.boundary _ hv, hw.near _ hv⟩

end
end FixedChart
