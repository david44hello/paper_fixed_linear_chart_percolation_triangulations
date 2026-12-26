-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Window
public import FixedChart.ThreeArms

@[expose] public section

/-! # The two nested landing exclusions for either end of a deep piece
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open SimpleGraph
variable {T : PeriodicTriangulation} {p : Patch T} {D : FixedChart.Disk p}
  {P : List T.V} {g : Excursion D P} {η ω : T.V → Bool} {c : Bool} {l : T.Label}
  {a b z u : T.V} {δ h : ℝ}

/-- A subpath with a return through the short boundary interval must
stay near the endpoint, or it gives two black arms and a white arm. -/
theorem prefix_near (hc : VertexCovered T) (par : PlaneParity T) (rims : ComponentRimsStatement T)
    (hr : T.IsRimOfLabel η c l P) (he : Exits p P) (R : RightSide g) (hg : Deep g)
    (H : Good D ω η δ h) (ha : a ∈ D.boundary)
    {q w : T.G.Walk a z} (hp : q.IsPath) (hf : Follows g q)
    (hq : ∀ v ∈ q.support, η v = c)
    (hw : ShortReturn R η c q w (4*δ*p.R))
    (X : T.G.Walk a u) (hX : X.IsPath) (hsub : q.support ⊆ X.support)
    (hbody : ∀ t ∈ X.support, t ∈ D.inside ∪ D.boundary)
    (hcol : ∀ t ∈ X.support, η t = c) (hu : ‖T.pos u - T.pos a‖ ≤ 4*δ*p.R) :
    ∀ t ∈ q.support, ‖T.pos t - T.pos a‖ < 2*h*p.R := by
  intro t ht
  by_contra! hd
  have hR := RingCount.radius_pos p
  have hhr := mul_pos H.pos hR
  have hh : h*p.R + T.dMax ≤ ‖T.pos t - T.pos a‖ := by
    linarith [p.edges,H.mesh_small]
  obtain ⟨x,y,third,hx,hy,hi,hc'⟩ := white_arm hc par rims hr he R hg hp hf hq hw hhr ht hh
  apply H.clean
  left
  refine double_route H.extension ha H.fine H.arm_scale H.second_scale.le H.mesh X third c (!c)
    hX (hsub ht) (by linarith) hbody hcol ?_ hu hi hc' hx hy ?_
  · rw [sub_self,norm_zero]; exact le_of_lt (by have := H.fine; positivity)
  · intro v hv hv'
    exact ((Bool.not_eq_self c).mp ((hc' v hv').symm.trans (hcol v hv))).elim

theorem no_short_side (hc : VertexCovered T) (par : PlaneParity T) (rims : ComponentRimsStatement T)
    (hr : T.IsRimOfLabel η c l P) (he : Exits p P) (R : RightSide g) (hg : Deep g)
    (H : Good D ω η δ h) {w : T.G.Walk g.a g.b} (hw : Window R w (4*δ*p.R)) :
    False := by
  have hmono := fun v hv => g.mono hr (v := v) hv
  have hn := prefix_near hc par rims hr he R hg H g.start g.path (fun _ _ h => h)
    hmono (hw.short_return hg η c) g.w g.path (fun _ hv => hv)
    (fun _ hv => g.contained hv) hmono (hw.near _ w.end_mem_support)
  obtain ⟨t,ht,hcore⟩ := hg
  exact hcore.not_gt (near_avoids_core g.start H.small (hn t ht))

/-- First contact from either short end interval. The subpath `q`
is directed from the chosen endpoint towards the landing vertex.
The rest of the piece is `tail`. -/
theorem landing (hc : VertexCovered T) (par : PlaneParity T) (rims : ComponentRimsStatement T)
    (hr : T.IsRimOfLabel η c l P) (he : Exits p P) (R : RightSide g) (hg : Deep g)
    (H : Good D ω η δ h) (ha : a ∈ D.boundary)
    (q : T.G.Walk a z) (tail : T.G.Walk z b)
    (hp : q.IsPath) (ht : tail.IsPath) (hf : Follows g q)
    (hq : q.support ⊆ g.w.support) (ht' : tail.support ⊆ g.w.support)
    (hcov : ∀ v ∈ g.w.support, v ∈ q.support ∨ v ∈ tail.support)
    {w : T.G.Walk a u} (hw : Window R w (δ*p.R))
    (π : T.G.Walk u z) (hπ : π.IsPath)
    (hregion : supported T R.cells π.support)
    (hbody : ∀ t ∈ π.support, t ∈ D.inside ∪ D.boundary)
    (hcol : ∀ t ∈ π.support, η t = c)
    (hm : ∀ t ∈ π.support, t ∈ g.w.support → t = z) :
    (∀ t ∈ q.support, ‖T.pos t - T.pos a‖ < 2*h*p.R) ∧
    (∀ t ∈ π.support, p.R/3 < ‖T.pos t - p.x‖) := by
  have hR := RingCount.radius_pos p
  have hδ := mul_pos H.fine hR
  have hm' : ∀ t ∈ q.support, t ∈ π.support → t = z := fun v hv hp' => hm v hp' (hq hv)
  have hw' : Window R w (4*δ*p.R) :=
    ⟨hw.region,hw.boundary,fun v hv => by linarith [hw.near v hv]⟩
  have hmono : ∀ t ∈ q.support, η t = c := fun _ h => g.mono hr (hq h)
  have hn : ∀ t ∈ q.support, ‖T.pos t - T.pos a‖ < 2*h*p.R := by
    refine prefix_near hc par rims hr he R hg H ha hp hf hmono
      (hw'.extend hg hf hregion hcol hm') (q.append π.reverse)
      (isPath_append_reverse hp hπ hm') ?_ ?_ ?_ (hw'.near _ w.end_mem_support)
    · intro v hv
      rw [Walk.mem_support_append_iff]
      exact Or.inl hv
    · intro v hv
      rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hv
      exact hv.elim (fun h => g.contained (hq h)) (hbody _)
    · intro v hv
      rw [Walk.mem_support_append_iff,Walk.support_reverse,List.mem_reverse] at hv
      exact hv.elim (hmono _) (hcol _)
  refine ⟨hn,misses_core_of_tail H.extension ha H.clean H.pos H.small H.mesh_small π tail hπ
    hbody hcol (by linarith [hw.near _ w.end_mem_support,H.arm_scale])
    (hn _ q.end_mem_support).le ht (fun _ h => g.contained (ht' h))
    (fun _ h => g.mono hr (ht' h)) (fun t h₁ h₂ => hm t h₁ (ht' h₂)) ?_⟩
  obtain ⟨v,hv,hcore⟩ := hg
  exact ⟨v,(hcov v hv).resolve_left (fun h => hcore.not_gt (near_avoids_core ha H.small (hn v h))),hcore⟩

end
end FixedChart
