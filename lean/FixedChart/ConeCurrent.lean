-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Defs
public import FixedChart.Chain
public import FixedChart.LinkPlan

@[expose] public section

/-! # The boundary current of a polygon from its exterior cone
Version 1. -/

set_option autoImplicit false

open PercolationRSW
open scoped Classical

namespace FixedChart
noncomputable section

namespace Winding

/-- Opposite spokes pair the two orientations of every spherical edge. -/
private theorem sphere_current_zero (S : FiniteSphericalTriangulation)
    (g : S.V → S.V → ℤ) :
    (∑ t : S.F, Chain.triangle g (S.verts t)) = 0 := by
  let e : (S.F × Fin 3) ≃ (S.F × Fin 3) :=
    ⟨S.oppSpoke, S.oppSpoke, S.oppSpoke_invol, S.oppSpoke_invol⟩
  let w (d : S.F × Fin 3) : ℤ :=
    g (S.verts d.1 (d.2 + 2)) (S.verts d.1 (d.2 + 1))
  calc
    _ = ∑ d : S.F × Fin 3, (w d - w (S.oppSpoke d)) := by
      simp only [Fintype.sum_prod_type, w, S.oppSpoke_verts_1,
        S.oppSpoke_verts_2, Chain.triangle, Chain.edge]
    _ = 0 := by
      rw [Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (Equiv.sum_comp e w).symm

/-- One complete turn from any starting index enumerates the link faces
exactly once. -/
private theorem cone_link_sum {T : PeriodicTriangulation} {p : Patch T}
    (M : Polygon p) (start : ℕ) (g : M.cone.S.F → ℤ) :
    (∑ z : ↥M.B.cycle.toFinset, g (M.cone.face (Sum.inr z))) =
      ∑ i ∈ Finset.range M.B.cycle.length, g (M.cone.stripAt (start + i)) := by
  let v (i : Fin M.B.cycle.length) : ↥M.B.cycle.toFinset :=
    ⟨M.B.atIndex (start + i.val),
      List.mem_toFinset.mpr
        ((M.B.on _).mp (Splitting.on_boundary M.B (start + i.val)))⟩
  have hv : Function.Bijective v := by
    refine (Nat.bijective_iff_injective_and_card v).mpr ⟨?_, ?_⟩
    · intro i j hij
      have he : M.B.atIndex (start + i.val) = M.B.atIndex (start + j.val) :=
        congrArg Subtype.val hij
      exact Fin.ext (cycleVertex_inj M.B.simple start i.isLt j.isLt he)
    · rw [Nat.card_fin, Nat.card_eq_fintype_card, Fintype.card_coe,
        List.toFinset_card_of_nodup M.B.simple.2.1]
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Equiv.sum_comp (Equiv.ofBijective v hv)
    (fun z => g (M.cone.face (Sum.inr z)))).symm

/-- The clockwise currents of the retained triangles sum to the negative
of the positively oriented boundary current. -/
theorem polygon_current {T : PeriodicTriangulation} {p : Patch T}
    (M : Polygon p) (start : ℕ) (f : T.V → T.V → ℤ) :
    (∑ t ∈ M.old, Chain.triangle f (T.triVerts t)) =
      - Chain.across f (fun i => M.B.atIndex (start + i)) M.B.cycle.length := by
  let g (u v : M.cone.S.V) : ℤ :=
    match M.cone.vertex u, M.cone.vertex v with
    | .inl x, .inl y => f x.val y.val
    | _, _ => 0
  let F (t : M.cone.S.F) : ℤ := Chain.triangle g (M.cone.S.verts t)
  have hold : (∑ t : ↥M.old, F (M.cone.face (Sum.inl t))) =
      ∑ t ∈ M.old, Chain.triangle f (T.triVerts t) := by
    rw [← Finset.sum_coe_sort M.old]
    refine Finset.sum_congr rfl fun t _ => ?_
    have he := fun j : Fin 3 =>
      M.cone.embed_valid (M.vertices t.val t.property j)
    simp only [F, M.cone.old, Chain.triangle, Function.comp_apply,
      Chain.edge, g, he]
  have hlink : (∑ i ∈ Finset.range M.B.cycle.length,
        F (M.cone.stripAt (start + i))) =
      Chain.across f (fun i => M.B.atIndex (start + i)) M.B.cycle.length := by
    unfold Chain.across
    refine Finset.sum_congr rfl fun i _ => ?_
    have he := fun k : ℕ =>
      M.cone.embed_valid (Or.inr (Splitting.on_boundary M.B k))
    unfold F
    rw [M.cone.strip_eq, Chain.tri_expansion, Nat.add_assoc start i 1]
    simp only [Chain.edge, g, Cone.apex, Equiv.apply_symm_apply, he,
      sub_self, zero_add, add_zero]
  have hs : (∑ t : M.cone.S.F, F t) = 0 :=
    sphere_current_zero M.cone.S g
  rw [← Equiv.sum_comp M.cone.face, Fintype.sum_sum_type,
    hold, cone_link_sum M start F, hlink] at hs
  exact eq_neg_of_add_eq_zero_left hs

end Winding

end
end FixedChart
