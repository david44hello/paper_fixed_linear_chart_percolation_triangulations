-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import Mathlib
public import FixedChart.Defs
public import FixedChart.Chain

@[expose] public section

set_option autoImplicit false

open PercolationRSW
open scoped Classical

namespace FixedChart
noncomputable section

namespace Chain

/-- An occurrence of the directed side from `u` to `v` among the faces in `F`. -/
def hit (S : FiniteSphericalTriangulation) (F : Finset S.F) (u v : S.V) : Prop :=
  ∃ t ∈ F, ∃ j, Block.side S u v t j

private theorem side_unique {S : FiniteSphericalTriangulation} {u v : S.V}
    {t s : S.F} {j k : Fin 3}
    (h : Block.side S u v t j) (h' : Block.side S u v s k) :
    t = s ∧ j = k :=
  S.oriented_edge_unique (h.2.trans h'.2.symm) (h.1.trans h'.1.symm)

private theorem edge_test {V : Type} (u v x y : V) :
    edge (test u v) x y = test u v x y - test v u x y := by
  by_cases h : y = u <;> simp [edge, test, h]

/-- Each directed side contributes exactly once if it occurs. -/
private theorem sum_test (S : FiniteSphericalTriangulation) (F : Finset S.F)
    (u v : S.V) :
    (∑ t ∈ F, ∑ j : Fin 3,
      test u v (S.verts t (j + 2)) (S.verts t (j + 1))) =
      if hit S F u v then 1 else 0 := by
  by_cases h : hit S F u v
  · rw [ite_eq_left h]
    obtain ⟨t, ht, j, hj⟩ := h
    rw [Finset.sum_eq_single_of_mem t ht]
    · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · unfold test
        apply ite_eq_left
        exact hj
      · intro k _ hkj
        unfold test
        apply ite_eq_right
        change ¬ Block.side S u v t k
        exact fun hk => hkj (side_unique hk hj).2
    · intro s _ hst
      apply Finset.sum_eq_zero
      intro k _
      unfold test
      apply ite_eq_right
      change ¬ Block.side S u v s k
      exact fun hk => hst (side_unique hk hj).1
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro t ht
    apply Finset.sum_eq_zero
    intro j _
    unfold test
    apply ite_eq_right
    exact fun hj => h ⟨t, ht, j, hj⟩

/-- The reverse side occurs precisely when the opposite face is present. -/
private theorem reverse_hit_iff {S : FiniteSphericalTriangulation}
    (F : Finset S.F) {u v : S.V} {t : S.F} {j : Fin 3}
    (h : Block.side S u v t j) :
    hit S F v u ↔ (S.oppSpoke (t, j)).1 ∈ F := by
  have ho : Block.side S v u (S.oppSpoke (t, j)).1 (S.oppSpoke (t, j)).2 :=
    ⟨(S.oppSpoke_verts_2 t j).trans h.2,
      (S.oppSpoke_verts_1 t j).trans h.1⟩
  constructor
  · rintro ⟨s, hs, k, hk⟩
    rw [← (side_unique hk ho).1]
    exact hs
  · intro hs
    exact ⟨_, hs, _, ho⟩

theorem flux_one (S : FiniteSphericalTriangulation) (F : Finset S.F) (u v : S.V) :
    flux S F (test u v) = 1 ↔ Block.boundary S (F : Set S.F) u v := by
  have hb : Block.boundary S (F : Set S.F) u v ↔
      hit S F u v ∧ ¬ hit S F v u := by
    constructor
    · rintro ⟨t, j, h, ht, ho⟩
      exact ⟨⟨t, ht, j, h⟩, fun hr => ho ((reverse_hit_iff F h).mp hr)⟩
    · rintro ⟨⟨t, ht, j, h⟩, hr⟩
      exact ⟨t, j, h, ht, fun ho => hr ((reverse_hit_iff F h).mpr ho)⟩
  rw [hb]
  simp only [flux, triangle, edge_test, Finset.sum_sub_distrib, sum_test]
  by_cases hf : hit S F u v <;> by_cases hr : hit S F v u <;> norm_num [hf, hr]

end Chain

end
end FixedChart
