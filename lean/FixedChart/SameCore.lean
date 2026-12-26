-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.SplitPath
public import FixedChart.Arm
public import FixedChart.Escape
public import FixedChart.Sphere
public import FixedChart.Parity

@[expose] public section

/-! # Directed core steps of walks with a common middle
Lemma 3.2, version 1.
-/

set_option autoImplicit false

open PercolationRSW SimpleGraph

namespace FixedChart
noncomputable section

/-! ## Subwalk occurrences -/

/-- Each of the three consecutive walks visits only vertices of the
full walk, including the two joining vertices. -/
theorem subwalk_support_subsets {V : Type*} {G : SimpleGraph V}
    {a b x y : V} {w : G.Walk a b}
    {P : G.Walk a x} {M : G.Walk x y} {Q : G.Walk y b}
    (hw : w = (P.append M).append Q) :
    P.support ⊆ w.support ∧ M.support ⊆ w.support ∧
      Q.support ⊆ w.support := by
  have hmem (v : V) : v ∈ w.support ↔
      (v ∈ P.support ∨ v ∈ M.support) ∨ v ∈ Q.support := by
    rw [hw, Walk.mem_support_append_iff, Walk.mem_support_append_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    exact (hmem v).mpr (Or.inl (Or.inl hv))
  · intro v hv
    exact (hmem v).mpr (Or.inl (Or.inr hv))
  · intro v hv
    exact (hmem v).mpr (Or.inr hv)

/-- Every directed step of the middle walk occurs in the full walk
with the same orientation. -/
theorem usesStep_of_subwalk {V : Type*} {G : SimpleGraph V}
    {a b x y u v : V} {w : G.Walk a b}
    {P : G.Walk a x} {M : G.Walk x y} {Q : G.Walk y b}
    (hw : w = (P.append M).append Q)
    (h : Count.UsesStep M.support u v) :
    Count.UsesStep w.support u v := by
  rw [hw, usesStep_append_iff, usesStep_append_iff]
  exact Or.inl (Or.inr h)

variable {T : PeriodicTriangulation}

/-- A consecutive middle walk inherits edge support in a region from
the full walk, for either direction of traversal. -/
theorem subwalk_supported {R : Set T.F} {a b x y : T.V}
    {w : T.G.Walk a b} {P : T.G.Walk a x}
    {M : T.G.Walk x y} {Q : T.G.Walk y b}
    (hw : w = (P.append M).append Q)
    (hs : supported T R w.support) :
    supported T R M.support := by
  intro t j h
  apply hs t j
  rcases h with h | h
  · exact Or.inl (usesStep_of_subwalk hw h)
  · exact Or.inr (usesStep_of_subwalk hw h)

/-- The same transfer when the full vertex list is given by an
equality with the support of a concatenation. -/
theorem subwalk_supported_of_support_eq {R : Set T.F} {L : List T.V}
    {a b x y : T.V} {P : T.G.Walk a x}
    {M : T.G.Walk x y} {Q : T.G.Walk y b}
    (hL : L = ((P.append M).append Q).support)
    (hs : supported T R L) :
    supported T R M.support := by
  rw [hL] at hs
  exact subwalk_supported (P := P) (M := M) (Q := Q) rfl hs

/-! ## Directed steps in the core -/

/-- Every vertex of a triangle carrying a nonzero weight lies
strictly inside the core. -/
theorem weighted_vertex_in_core (p : Patch T)
    (t : ↥p.w.support) (j : Fin 3) :
    ‖T.pos (T.triVerts t.val j) - p.x‖ < p.R / 3 := by
  have htri := dist_triangle (T.pos (T.triVerts t.val j))
    (T.barycenter t.val) p.x
  simp only [dist_eq_norm] at htri
  linarith only [htri, arm_vertex_barycenter_le T t.val j,
    p.inside t.val t.property, p.edges, p.size, T.dMax_pos]

/-- If both end pieces avoid the closed core, every directed step
starting in the core occurs precisely when it occurs in the middle. -/
theorem core_step_iff_middle {p : Patch T} {a b x y u v : T.V}
    {w : T.G.Walk a b} {P : T.G.Walk a x}
    {M : T.G.Walk x y} {Q : T.G.Walk y b}
    (hw : w = (P.append M).append Q)
    (hP : ∀ z ∈ P.support, p.R / 3 < ‖T.pos z - p.x‖)
    (hQ : ∀ z ∈ Q.support, p.R / 3 < ‖T.pos z - p.x‖)
    (hu : ‖T.pos u - p.x‖ ≤ p.R / 3) :
    Count.UsesStep w.support u v ↔ Count.UsesStep M.support u v := by
  constructor
  · intro h
    rw [hw, usesStep_append_iff, usesStep_append_iff] at h
    have hPM := h.resolve_right (fun hs => hu.not_gt (hQ u (step_mem hs).1))
    exact hPM.resolve_left (fun hs => hu.not_gt (hP u (step_mem hs).1))
  · exact usesStep_of_subwalk hw

/-- Two walks with a common directed middle and four end pieces
avoiding the closed core agree on every directed edge of every
weighted triangle. The full walks may have different endpoints. -/
theorem same_core_steps (p : Patch T)
    {a1 b1 a2 b2 x y : T.V}
    (w1 : T.G.Walk a1 b1) (w2 : T.G.Walk a2 b2)
    (P1 : T.G.Walk a1 x) (P2 : T.G.Walk a2 x)
    (M : T.G.Walk x y)
    (Q1 : T.G.Walk y b1) (Q2 : T.G.Walk y b2)
    (hw1 : w1 = (P1.append M).append Q1)
    (hw2 : w2 = (P2.append M).append Q2)
    (hP1 : ∀ z ∈ P1.support, p.R / 3 < ‖T.pos z - p.x‖)
    (hQ1 : ∀ z ∈ Q1.support, p.R / 3 < ‖T.pos z - p.x‖)
    (hP2 : ∀ z ∈ P2.support, p.R / 3 < ‖T.pos z - p.x‖)
    (hQ2 : ∀ z ∈ Q2.support, p.R / 3 < ‖T.pos z - p.x‖)
    (t : ↥p.w.support) (j : Fin 3) :
    Count.UsesStep w1.support
      (T.triVerts t.val (j+2)) (T.triVerts t.val (j+1)) ↔
    Count.UsesStep w2.support
      (T.triVerts t.val (j+2)) (T.triVerts t.val (j+1)) := by
  have hu := (weighted_vertex_in_core p t (j+2)).le
  rw [core_step_iff_middle (p := p) hw1 hP1 hQ1 hu,
    core_step_iff_middle (p := p) hw2 hP2 hQ2 hu]

end
end FixedChart
