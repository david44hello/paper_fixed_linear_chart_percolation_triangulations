-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Connect
public import FixedChart.Ends
public import FixedChart.Forced
public import FixedChart.BreakWalk

@[expose] public section

/-! # A connecting path cannot avoid the crosscut
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open SimpleGraph
variable {T : PeriodicTriangulation} {p : Patch T} {D : FixedChart.Disk p}
  {P : List T.V} {g : Excursion D P} {η ω : T.V → Bool} {c : Bool} {l : T.Label}
  {a b u v x y : T.V} {R : RightSide g} {δ h : ℝ}

def AtEnd (R : RightSide g) (a u : T.V) (δ : ℝ) :=
  ∃ w : T.G.Walk a u, Window R w (δ*p.R)

theorem must_meet (hc : VertexCovered T) (par : PlaneParity T) (rims : ComponentRimsStatement T)
    (hr : T.IsRimOfLabel η c l P) (he : Exits p P) (hg : Deep g)
    (H : Good D ω η δ h)
    (ha : AtEnd R g.a u δ) (hb : AtEnd R g.b v δ)
    (link : ConnectedToPiece R η c u)
    {w : T.G.Walk u v} (hs : Along R η c w) : ∃ z ∈ w.support, z ∈ g.w.support := by
  by_contra! hmiss
  obtain ⟨z,A,B,hA,hB,ha',hb',⟨hz,hza⟩,_,hzb⟩ := link.join hs hmiss
  have h₁ := (landing_left hc par rims hr he R hg H hz ha A hA ha'.side ha'.body ha'.color hza).1
  have h₂ := (landing_right hc par rims hr he R hg H hz hb B hB hb'.side hb'.body hb'.color hzb).1
  obtain ⟨m,hm,hmc⟩ := hg
  exact hmc.not_gt (((mem_support_iff_takeUntil_or_dropUntil g.w hz).mp hm).elim (h₁ m) (h₂ m))

theorem Along.parts {w : T.G.Walk u v} {A : T.G.Walk u x} {M : T.G.Walk x y} {B : T.G.Walk v y}
    (hs : Along R η c w) (hw : w = (A.append M).append B.reverse) :
    Along R η c A ∧ Along R η c M ∧ Along R η c B := by
  subst w
  have split {x y z : T.V} {l : T.G.Walk x y} {r : T.G.Walk y z}
      (h : Along R η c (l.append r)) : Along R η c l ∧ Along R η c r := by
    constructor
    · refine h.restrict ?_ ?_
      · intro i hi
        rw [Walk.mem_support_append_iff]
        exact Or.inl hi
      · intro i j hij
        rw [usesStep_append_iff]
        exact Or.inl hij
    · refine h.restrict ?_ ?_
      · intro i hi
        rw [Walk.mem_support_append_iff]
        exact Or.inr hi
      · intro i j hij
        rw [usesStep_append_iff]
        exact Or.inr hij
  obtain ⟨hAM,hB⟩ := split hs
  obtain ⟨hA,hM⟩ := split hAM
  exact ⟨hA,hM,by simpa using hB.reverse⟩

/-- First and last contacts occur on opposite sides of every core visit.
The middle walk is forced, including its orientation. -/
theorem common_middle (hc : VertexCovered T) (par : PlaneParity T) (rims : ComponentRimsStatement T)
    (hr : T.IsRimOfLabel η c l P) (he : Exits p P) (hg : Deep g)
    (H : Good D ω η δ h) (ha : AtEnd R g.a u δ) (hb : AtEnd R g.b v δ)
    (link : ConnectedToPiece R η c u)
    {w : T.G.Walk u v} (hs : Along R η c w) (hp : w.IsPath) :
    ∃ (x y : T.V) (M : T.G.Walk x y)
      (A : T.G.Walk g.a x) (B : T.G.Walk y g.b)
      (U : T.G.Walk u x) (V : T.G.Walk y v),
      g.w = (A.append M).append B ∧ w = (U.append M).append V ∧
      (∀ z ∈ A.support, p.R/3 < ‖T.pos z - p.x‖) ∧
      (∀ z ∈ B.support, p.R/3 < ‖T.pos z - p.x‖) ∧
      (∀ z ∈ U.support, p.R/3 < ‖T.pos z - p.x‖) ∧
      (∀ z ∈ V.support, p.R/3 < ‖T.pos z - p.x‖) := by
  obtain ⟨x,hx,y,hy,U,M,V,hW,hU,hM,hV,hu,hv,_⟩ :=
    first_last_contact (S := {z | z ∈ g.w.support}) hp (must_meet hc par rims hr he hg H ha hb link hs)
  obtain ⟨su,sm,sv⟩ := hs.parts hW
  obtain ⟨hA,hoU⟩ := landing_left hc par rims hr he R hg H hx ha U hU su.side su.body su.color hu
  obtain ⟨hB,hoV⟩ := landing_right hc par rims hr he R hg H hy hb V hV sv.side sv.body sv.color hv
  obtain ⟨z,hz,hcZ⟩ := hg
  obtain ⟨N,hN,hpN,hpart⟩ := exists_middle_of_missed_vertex g.path hx hy hz
    (fun h => hcZ.not_gt (hA _ h)) (fun h => hcZ.not_gt (hB _ h))
  have hmono (t) (ht : t ∈ N.support) : η t = c := by
    apply g.mono hr
    rw [hN,Walk.mem_support_append_iff,Walk.mem_support_append_iff]
    exact Or.inl (Or.inr ht)
  have hEq := right_forced_path hc par rims hr he R N M hpN hM
    (fun _ _ h => h.imp (hpart _ _) (hpart _ _)) sm.side sm.color hmono
  subst N
  exact ⟨x,y,M,_,_,U,V.reverse,hN,hW,hA,hB,hoU,fun t ht => hoV t (by simpa using ht)⟩

end
end FixedChart
