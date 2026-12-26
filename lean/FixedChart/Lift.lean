-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Splice
public import FixedChart.OnWalk

@[expose] public section

/-! # Lifting a monochromatic crosscut to the two-fan cycle

The simple cycle through the distinguished hub in Lemma 3.2.
Version 1.
-/

set_option autoImplicit false

open PercolationRSW SimpleGraph
open scoped Sym2

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation} {p : Patch T} {B : Frontier p}
  {A : Diagram B} {C : Cap p} {P : List T.V} {g : Excursion B.D P}
  {η ω : T.V → Bool} {i j : ℕ} {c : Bool}

/-- Lift a deep monochromatic piece to the cap and close it through
the distinguished hub, preserving all directed steps of the piece. -/
theorem lift_cycle (hc : Copy A C) (hg : Deep g) (he : Extends p ω η) (hcol : C.color = c)
    (hmono : ∀ v ∈ g.w.support, η v = c) (R : FanRegion (A.regions P g hg) C i j) :
    ∃ Q : Block.Cycle C.sphere.G (C.hub true),
      Q.a = C.up g.a ∧ Q.b = C.up g.b ∧
      (∀ u v, Q.step u v ↔ hubBoundary C g u v) ∧
      (∀ v ∈ Q.points, C.spins ω v = c) := by
  have keep {v : T.V} (hv : v ∈ g.w.support) : v ∈ C.retained :=
    (hc.vertices v).mpr (g.contained hv)
  have agree (v : T.V) (hv : v ∈ C.retained) : η v = ω v := by
    apply he.2 v
    linarith only [B.D.outer v ((hc.vertices v).mp hv), p.edges, T.dMax_pos]
  have hinj : Set.InjOn C.up {v | v ∈ g.w.support} := by
    intro x hx y hy hxy
    exact C.up_inj (keep hx) (keep hy) hxy
  have hadj : ∀ u v, Count.UsesStep g.w.support u v →
      C.sphere.G.Adj (C.up u) (C.up v) := by
    intro u v hs
    obtain ⟨hu, hv⟩ := step_mem hs
    have huv := step_adjacency g.w hs
    refine (hc.edges u (keep hu) v (keep hv)).mpr ⟨huv, ?_⟩
    rcases g.step_inside hg hs with hi | hi
    · exact A.lifts u v hi huv
    · rw [Sym2.eq_swap]
      exact A.lifts v u hi huv.symm
  obtain ⟨w, hw, hp⟩ :=
    project_path (J := C.sphere.G) g.w C.up hadj g.path hinj
  have hne : C.up g.a ≠ C.up g.b := by
    intro h
    exact g.different (hinj g.w.start_mem_support g.w.end_mem_support h)
  have hav : C.hub true ∉ w.support := by
    rw [hw]
    intro h
    obtain ⟨x, hx, heq⟩ := List.mem_map.mp h
    exact C.up_ne (keep hx) true heq
  let Q : Block.Cycle C.sphere.G (C.hub true) :=
    ⟨C.up g.a, C.up g.b, hne, R.edgeA, R.edgeB, w, hp, hav⟩
  refine ⟨Q, rfl, rfl, ?_, ?_⟩
  · intro u v
    simp only [Block.Cycle.step, Q, hubBoundary, hw, mapped_step]
  · intro v hv
    change v = C.hub true ∨ v ∈ w.support at hv
    rcases hv with rfl | hv
    · simp [C.spin_hub, hcol]
    · rw [hw] at hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      rw [C.spin_up ω (keep hx), ← agree x (keep hx)]
      exact hmono x hx

end
end FixedChart
