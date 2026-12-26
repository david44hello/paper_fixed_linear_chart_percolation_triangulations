-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Separation
public import FixedChart.SplitPath
public import FixedChart.Detour

@[expose] public section

/-! # Rigidity of a simple path on the right of a crosscut

Separation on the right in Lemma 3.2.
Version 1.
-/

set_option autoImplicit false

open BulkTransport PercolationRSW SimpleGraph

namespace FixedChart
noncomputable section

private theorem path_cons_parts {V : Type} {G : SimpleGraph V}
    {x z y : V} {e : G.Adj x z} {q : G.Walk z y}
    (hp : (Walk.cons e q).IsPath) :
    x ∉ q.support ∧ q.IsPath := by
  simpa only [Walk.isPath_def, Walk.support_cons, List.nodup_cons] using hp

/-- Two simple paths with the same ordered endpoints coincide if every
undirected edge of the first is traversed by the second. -/
theorem forced_path {V : Type} {G : SimpleGraph V} {x y : V}
    (q w : G.Walk x y) (hq : q.IsPath) (hw : w.IsPath)
    (h : ∀ u v, traversed q.support u v → traversed w.support u v) :
    q = w := by
  revert w hq hw h
  induction q with
  | nil =>
    intro w _ hw _
    cases w with
    | nil => rfl
    | cons f w =>
      exact ((path_cons_parts hw).1 w.end_mem_support).elim
  | @cons x z y e q ih =>
    intro w hq hw h
    obtain ⟨hxq, hq'⟩ := path_cons_parts hq
    cases w with
    | nil =>
      exact (hxq q.end_mem_support).elim
    | cons f w =>
      obtain ⟨hxw, hw'⟩ := path_cons_parts hw
      -- The edge leaving x cannot be traversed towards x.
      have hfirst : Count.UsesStep (Walk.cons e q).support x z :=
        (usesStep_cons_iff e q).mpr (Or.inl ⟨rfl, rfl⟩)
      have hforward : Count.UsesStep (Walk.cons f w).support x z := by
        rcases h x z (Or.inl hfirst) with hs | hs
        · exact hs
        · exact (step_not_start hw hs rfl).elim
      -- A later occurrence would repeat the starting vertex.
      obtain ⟨_, rfl⟩ := ((usesStep_cons_iff f w).mp hforward).resolve_right
        (fun hs => hxw (step_mem hs).1)
      refine congrArg (Walk.cons e) (ih w hq' hw' ?_)
      intro u v ht
      -- Neither endpoint of a required tail edge can be x.
      obtain ⟨hu, hv⟩ : u ∈ q.support ∧ v ∈ q.support :=
        ht.elim step_mem (fun hs => (step_mem hs).symm)
      have hxu : x ≠ u := fun he => hxq (he.symm ▸ hu)
      have hxv : x ≠ v := fun he => hxq (he.symm ▸ hv)
      have huv := h u v
      simp only [traversed, usesStep_cons_iff, hxu, hxv, false_and,
        false_or] at huv
      exact huv ht

variable {T : PeriodicTriangulation} {p : Patch T} {D : FixedChart.Disk p}
  {P : List T.V} {g : Excursion D P} {η : T.V → Bool} {c : Bool} {l : T.Label}

/-- A simple path of the rim color in the closed right disk coincides
with the simple crosscut segment joining the same ordered endpoints.
The segment may follow either orientation of the crosscut. -/
theorem right_forced_path (hc : VertexCovered T) (par : PlaneParity T)
    (rims : ComponentRimsStatement T) (hr : T.IsRimOfLabel η c l P)
    (he : Exits p P) (R : RightSide g) {a b : T.V}
    (q w : T.G.Walk a b) (hq : q.IsPath) (hw : w.IsPath)
    (hpart : Follows g q) (hregion : supported T R.cells w.support)
    (hcolw : ∀ v ∈ w.support, η v = c)
    (hcolq : ∀ v ∈ q.support, η v = c) :
    q = w := by
  exact forced_path q w hq hw
    (right_bridge hc par rims hr he R q w hq hpart hregion hcolw hcolq)

end
end FixedChart
