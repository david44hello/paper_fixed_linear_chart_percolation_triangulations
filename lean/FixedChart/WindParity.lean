-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Defs
public import FixedChart.Winding
public import FixedChart.Parity

@[expose] public section

/-! # Plane cut parity from winding numbers
Version 1.
-/

set_option autoImplicit false

open BulkTransport PercolationRSW
open scoped Classical

namespace FixedChart
noncomputable section
namespace Winding

/-- An edge missed in both directions contributes zero, even when
the walk has repeated vertices. -/
theorem walk_zero {V : Type} {L : List V} {u v : V}
    (h : ¬ traversed L u v) :
    Chain.walk (Chain.test u v) L = 0 := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    cases L with
    | nil => rfl
    | cons y L =>
      have hxy : ¬ (x = u ∧ y = v) := by
        rintro ⟨rfl, rfl⟩
        exact h (Or.inl ⟨[], L, rfl⟩)
      have hyx : ¬ (y = u ∧ x = v) := by
        rintro ⟨rfl, rfl⟩
        exact h (Or.inr ⟨[], L, rfl⟩)
      have ht : ¬ traversed (y :: L) u v := by
        rintro (⟨s, r, he⟩ | ⟨s, r, he⟩)
        · exact h (Or.inl ⟨x :: s, r, congrArg (List.cons x) he⟩)
        · exact h (Or.inr ⟨x :: s, r, congrArg (List.cons x) he⟩)
      simp only [Chain.walk, ih ht, add_zero]
      unfold Chain.edge Chain.test
      rw [ite_eq_right hxy, ite_eq_right hyx, sub_self]

private theorem walk_cons_of_ne {V : Type} {x u v : V}
    (hu : x ≠ u) (hv : x ≠ v) (L : List V) :
    Chain.walk (Chain.test u v) (x :: L) =
      Chain.walk (Chain.test u v) L := by
  cases L with
  | nil => rfl
  | cons y L => simp [Chain.walk, Chain.edge, Chain.test, hu, hv]

/-- On a list without repeated vertices, a directed step contributes
exactly one to its own edge test. -/
theorem walk_one {V : Type} {L : List V} {u v : V}
    (hn : L.Nodup) (h : FixedChart.Count.UsesStep L u v) :
    Chain.walk (Chain.test u v) L = 1 := by
  obtain ⟨s, r, rfl⟩ := h
  induction s with
  | nil =>
    change (u :: v :: r).Nodup at hn
    have hu := (List.nodup_cons.mp hn).1
    have huv : u ≠ v := fun e => hu (List.mem_cons.mpr (Or.inl e))
    have ht : ¬ traversed (v :: r) u v := by
      rintro (hs | hs)
      · exact hu (step_mem hs).1
      · exact hu (step_mem hs).2
    simp only [List.nil_append, Chain.walk, walk_zero ht, add_zero]
    simp [Chain.edge, Chain.test, huv]
  | cons x s ih =>
    rw [List.cons_append, List.nodup_cons] at hn
    have hxu : x ≠ u := fun e => hn.1 (by simp [e])
    have hxv : x ≠ v := fun e => hn.1 (by simp [e])
    rw [List.cons_append, walk_cons_of_ne hxu hxv]
    exact ih hn.2

/-- Reversing the tested orientation negates the signed current. -/
private theorem walk_swap {V : Type} (u v : V) (L : List V) :
    Chain.walk (Chain.test u v) L = -Chain.walk (Chain.test v u) L := by
  have ht (x y : V) : Chain.test u v x y = Chain.test v u y x := by
    unfold Chain.test
    exact if_congr and_comm rfl rfl
  induction L with
  | nil => simp [Chain.walk]
  | cons x L ih =>
    cases L with
    | nil => simp [Chain.walk]
    | cons y L =>
      simp only [Chain.walk, Chain.edge, ht, ih]
      abel

private def windBit (n : ℤ) : Bool :=
  if n % 2 = 0 then false else true

private theorem windBit_ne {m n : ℤ}
    (h : m - n = 1 ∨ m - n = -1) :
    windBit m ≠ windBit n := by
  unfold windBit
  split_ifs <;> simp <;> omega

/-- Across an edge missed by the return walk, the winding parity
changes precisely when the simple path uses the edge. -/
private theorem windBit_jump {V : Type} {L M : List V} {u v : V}
    {m n : ℤ} (hn : L.Nodup) (hw : ¬ traversed M u v)
    (hj : m - n =
      Chain.walk (Chain.test u v) L - Chain.walk (Chain.test u v) M) :
    windBit m ≠ windBit n ↔ traversed L u v := by
  rw [walk_zero hw, sub_zero] at hj
  constructor
  · intro hne
    by_contra h
    rw [walk_zero h] at hj
    exact hne (congrArg windBit (sub_eq_zero.mp hj))
  · intro h
    apply windBit_ne
    rw [hj]
    rcases h with hs | hs
    · exact Or.inl (walk_one hn hs)
    · right
      rw [walk_swap u v L, walk_one hn hs]

/-- Color each face by the winding parity of the path closed along
the reverse of the return walk. Away from both traces, every incident
face gives the same vertex color. -/
theorem parity {T : PeriodicTriangulation} (hc : VertexCovered T)
    (D : Index T) : PlaneParity T := by
  intro a b q w hq
  unfold VertexCovered at hc
  choose face corner hface using hc
  let F (t : T.F) : Bool := windBit (current q w (D.ray t))
  refine ⟨F, fun z => F (face z), ?_, ?_⟩
  · intro t j
    exact fun hw => windBit_jump hq.support_nodup hw (D.jump q w t j)
  · intro z hzq hzw t j ht
    exact congrArg windBit
      (D.away q w z hzq hzw t j (face z) (corner z) ht (hface z))

end Winding
end
end FixedChart
