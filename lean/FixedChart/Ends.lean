-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.SplitPath
public import FixedChart.Landing

@[expose] public section

/-! # Landing exclusions at the two ends of a deep piece
Version 1. -/

set_option autoImplicit false

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open SimpleGraph

variable {T : PeriodicTriangulation} {p : Patch T} {D : FixedChart.Disk p}
  {P : List T.V} {g : Excursion D P} {η ω : T.V → Bool} {c : Bool} {l : T.Label}
  {δ h : ℝ}

/-- A first contact from the short interval at `g.a` leaves both
the prefix through the contact and the connecting path outside the core. -/
theorem landing_left (hc : VertexCovered T) (par : PlaneParity T) (rims : ComponentRimsStatement T)
    (hr : T.IsRimOfLabel η c l P) (he : Exits p P) (R : RightSide g) (hg : Deep g)
    (H : Good D ω η δ h) {u z : T.V} (hz : z ∈ g.w.support)
    (hwin : ∃ w : T.G.Walk g.a u, Window R w (δ*p.R))
    (π : T.G.Walk u z) (hπ : π.IsPath)
    (hregion : supported T R.cells π.support)
    (hbody : ∀ t ∈ π.support, t ∈ D.inside ∪ D.boundary)
    (hcol : ∀ t ∈ π.support, η t = c)
    (hm : ∀ t ∈ π.support, t ∈ g.w.support → t = z) :
    (∀ t ∈ (g.w.takeUntil z hz).support, p.R/3 < ‖T.pos t - p.x‖) ∧
    (∀ t ∈ π.support, p.R/3 < ‖T.pos t - p.x‖) := by
  obtain ⟨w, hw⟩ := hwin
  obtain ⟨hp, ht, _⟩ := isPath_takeUntil_dropUntil g.path hz
  have hf : Follows g (g.w.takeUntil z hz) := by
    intro x y hstep
    rcases hstep with hxy | hyx
    · exact Or.inl (usesStep_of_takeUntil (q := g.w) hz hxy)
    · exact Or.inr (usesStep_of_takeUntil (q := g.w) hz hyx)
  have hsplit (v : T.V) :=
    mem_support_iff_takeUntil_or_dropUntil (u := v) g.w hz
  obtain ⟨hnear, hmiss⟩ := landing hc par rims hr he R hg H g.start
    (g.w.takeUntil z hz) (g.w.dropUntil z hz) hp ht hf
    (fun v hv => (hsplit v).mpr (Or.inl hv))
    (fun v hv => (hsplit v).mpr (Or.inr hv))
    (fun v hv => (hsplit v).mp hv)
    hw π hπ hregion hbody hcol hm
  exact ⟨fun t ht => near_avoids_core g.start H.small (hnear t ht), hmiss⟩

/-- A first contact from the short interval at `g.b` leaves both
the suffix from the contact and the connecting path outside the core. -/
theorem landing_right (hc : VertexCovered T) (par : PlaneParity T) (rims : ComponentRimsStatement T)
    (hr : T.IsRimOfLabel η c l P) (he : Exits p P) (R : RightSide g) (hg : Deep g)
    (H : Good D ω η δ h) {u z : T.V} (hz : z ∈ g.w.support)
    (hwin : ∃ w : T.G.Walk g.b u, Window R w (δ*p.R))
    (π : T.G.Walk u z) (hπ : π.IsPath)
    (hregion : supported T R.cells π.support)
    (hbody : ∀ t ∈ π.support, t ∈ D.inside ∪ D.boundary)
    (hcol : ∀ t ∈ π.support, η t = c)
    (hm : ∀ t ∈ π.support, t ∈ g.w.support → t = z) :
    (∀ t ∈ (g.w.dropUntil z hz).support, p.R/3 < ‖T.pos t - p.x‖) ∧
    (∀ t ∈ π.support, p.R/3 < ‖T.pos t - p.x‖) := by
  obtain ⟨w, hw⟩ := hwin
  obtain ⟨hp, ht, _⟩ := isPath_takeUntil_dropUntil g.path hz
  have hf : Follows g (g.w.dropUntil z hz).reverse := by
    intro x y hstep
    unfold traversed at hstep
    rw [usesStep_reverse_iff, usesStep_reverse_iff] at hstep
    rcases hstep with hyx | hxy
    · exact Or.inr (usesStep_of_dropUntil (q := g.w) hz hyx)
    · exact Or.inl (usesStep_of_dropUntil (q := g.w) hz hxy)
  have hsplit (v : T.V) : v ∈ g.w.support ↔
      v ∈ (g.w.dropUntil z hz).reverse.support ∨
      v ∈ (g.w.takeUntil z hz).reverse.support := by
    simp only [Walk.support_reverse, List.mem_reverse]
    exact (mem_support_iff_takeUntil_or_dropUntil (u := v) g.w hz).trans or_comm
  obtain ⟨hnear, hmiss⟩ := landing hc par rims hr he R hg H g.finish
    (g.w.dropUntil z hz).reverse (g.w.takeUntil z hz).reverse
    ht.reverse hp.reverse hf
    (fun v hv => (hsplit v).mpr (Or.inl hv))
    (fun v hv => (hsplit v).mpr (Or.inr hv))
    (fun v hv => (hsplit v).mp hv)
    hw π hπ hregion hbody hcol hm
  simp only [Walk.support_reverse, List.mem_reverse] at hnear
  exact ⟨fun t ht => near_avoids_core g.finish H.small (hnear t ht), hmiss⟩

end
end FixedChart
