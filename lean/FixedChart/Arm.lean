-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import PercolationRSW.TwoSiteGates

@[expose] public section

/-! # A contributing parent rim witnesses a child arm
Section 5, version 1. -/

set_option autoImplicit false

open PercolationRSW SimpleGraph
open scoped Classical

namespace FixedChart
noncomputable section

theorem arm_vertex_barycenter_le (T : PeriodicTriangulation)
    (t : T.F) (i : Fin 3) :
    ‖T.pos (T.triVerts t i) - T.barycenter t‖ ≤ T.dMax := by
  let u (j : Fin 3) := T.pos (T.triVerts t i) - T.pos (T.triVerts t j)
  have hu (j : Fin 3) : ‖u j‖ ≤ T.dMax := T.tri_vertex_dist_le_dMax t i j
  have h : T.pos (T.triVerts t i) - T.barycenter t = (u 0 + u 1 + u 2) / 3 := by
    simp only [PeriodicTriangulation.barycenter, triBarycenter,
      PeriodicTriangulation.triPos, u]
    ring
  rw [h, norm_div, show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num]
  linarith only [hu 0, hu 1, hu 2, norm_add_le (u 0) (u 1),
    norm_add_le (u 0 + u 1) (u 2)]

/-- Join two visited vertices by reversing one prefix and appending
the other. Every vertex of the resulting walk belongs to the list. -/
theorem walk_between_vertices {V : Type*} {G : SimpleGraph V}
    {P : List V} (hP : IsVertexWalk G P) {u v : V}
    (hu : u ∈ P) (hv : v ∈ P) :
    ∃ w : G.Walk u v, ∀ z ∈ w.support, z ∈ P := by
  have hne : P ≠ [] := by
    intro he
    simp [he] at hu
  obtain ⟨w, hw⟩ := walk_of_isVertexWalk P hne hP
  rw [← hw] at hu hv ⊢
  refine ⟨(w.takeUntil u hu).reverse.append (w.takeUntil v hv), ?_⟩
  intro z hz
  rw [Walk.mem_support_append_iff] at hz
  rcases hz with hz | hz
  · rw [Walk.support_reverse, List.mem_reverse] at hz
    exact Walk.support_takeUntil_subset_support _ _ hz
  · exact Walk.support_takeUntil_subset_support _ _ hz

/-- A rim leaving the parent double disk and carrying a nonzero
child contribution witnesses a one-arm event about the child center. -/
theorem parent_arm {T : PeriodicTriangulation} (p q : Patch T) (hd : q.d = p.d)
    (hx : ‖q.x - p.x‖ ≤ p.R / 3) (hr : q.R ≤ p.R / 20)
    {η : T.V → Bool} {l : T.Label} (hl : Leaves p η l)
    (hw : weighted (T := T) q.w η l ≠ 0) :
    ∃ c : Bool, η ∈ armEvent T (fun _ : Fin 1 => c) q.x (2*q.R) (p.R/2) := by
  have htag : ∃ t ∈ q.w.support, T.Zval η l t ≠ 0 := by
    by_contra! h
    apply hw
    exact Finset.sum_eq_zero (fun t ht => by simp [h t ht])
  obtain ⟨t, ht, hz⟩ := htag
  have htf : t ∈ T.taggedFaces l :=
    BulkTransport.faces_iff.mp (BulkTransport.Dual.active_of_Z hz).2
  obtain ⟨c, P, hP, v, hv, hfar⟩ := hl
  obtain ⟨i, j, hu, _⟩ := hP.2.2.2.2 t htf
  have hq : 0 < q.R := by
    linarith only [q.inside t ht, norm_nonneg (T.barycenter t - q.x)]
  have hsep : 2 * q.R < p.R / 2 := by
    linarith only [hq, hr]
  have hin : ‖T.pos P[i.val] - q.x‖ < 2 * q.R := by
    have hb := arm_vertex_barycenter_le T t (j + 2)
    rw [hu] at hb
    have htri : ‖T.pos P[i.val] - q.x‖ ≤
        ‖T.pos P[i.val] - T.barycenter t‖ + ‖T.barycenter t - q.x‖ := by
      simpa only [dist_eq_norm] using
        dist_triangle (T.pos P[i.val]) (T.barycenter t) q.x
    linarith only [htri, hb, q.inside t ht, p.edges, hd, q.size, hq]
  have hout : p.R / 2 ≤ ‖T.pos v - q.x‖ := by
    have htri : ‖T.pos v - p.x‖ ≤ ‖T.pos v - q.x‖ + ‖q.x - p.x‖ := by
      simpa only [dist_eq_norm] using dist_triangle (T.pos v) q.x p.x
    linarith only [htri, hfar, hx, hq, hr]
  have hwalk : IsVertexWalk T.G P := by
    intro k hk
    let a : Fin P.length := ⟨k, by omega⟩
    have hm : (a.val + 1) % P.length = k + 1 := Nat.mod_eq_of_lt hk
    simpa only [hm] using hP.2.1.2.2 a
  have hi : P[i.val] ∈ P := List.getElem_mem i.isLt
  obtain ⟨w, hsub⟩ := walk_between_vertices hwalk hi hv
  obtain ⟨A, hA⟩ := exists_arm_of_monochromatic_walk T Set.univ c q.x hsep η w
    (fun z h => ⟨hP.2.2.1 z (hsub z h), Set.mem_univ _⟩) hin hout
  refine ⟨c, fun _ => A, 0, fun _ => hA, ?_, ?_⟩
  · intro a b hne
    exact (hne (Subsingleton.elim a b)).elim
  · intro a b hlt
    exfalso
    omega

end
end FixedChart
