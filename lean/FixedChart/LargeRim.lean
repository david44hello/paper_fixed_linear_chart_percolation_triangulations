-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs

@[expose] public section

set_option autoImplicit false

open PercolationRSW CriticalCharts
open scoped Classical

namespace FixedChart
noncomputable section

private theorem barycenter_vertex_le (T : PeriodicTriangulation) (t : T.F) (i : Fin 3) :
    ‖T.barycenter t - T.pos (T.triVerts t i)‖ ≤ T.dMax := by
  let u (j : Fin 3) := T.pos (T.triVerts t j) - T.pos (T.triVerts t i)
  have hu (j : Fin 3) : ‖u j‖ ≤ T.dMax := T.tri_vertex_dist_le_dMax t j i
  have h : T.barycenter t - T.pos (T.triVerts t i) = (u 0 + u 1 + u 2) / 3 := by
    simp only [PeriodicTriangulation.barycenter, triBarycenter,
      PeriodicTriangulation.triPos, u]
    ring
  rw [h, norm_div, show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num]
  linarith only [hu 0, hu 1, hu 2, norm_add_le (u 0) (u 1),
    norm_add_le (u 0 + u 1) (u 2)]

/-- If the component contains no dual vertex, every tagged face is
an endpoint of the same dual edge. -/
private theorem isolated_tag_faces {T : PeriodicTriangulation}
    {ω : T.V → Bool} {l : T.Label} (ha : T.IsActiveLabel ω l)
    (hi : ¬ ∃ t : T.F, ¬ T.vertexOnDualSet l.1 t ∧ ∃ j : Fin 3, (t, j) ∈ l.2) :
    ∃ d : T.F × Fin 3, ∀ t ∈ T.taggedFaces l,
      t = d.1 ∨ t = (T.oppSpoke d).1 := by
  obtain ⟨d, hd, hc⟩ := ha.2.2
  have onWall (a : T.F × Fin 3) (he : T.dualEdgeOfSpoke a = T.dualEdgeOfSpoke d) :
      T.vertexOnDualSet l.1 a.1 := by
    by_contra hu
    have hm : a ∈ l.2 := by
      rw [hc]
      exact ⟨hd, by rwa [he], Or.inl he.symm⟩
    exact hi ⟨a.1, hu, a.2, hm⟩
  refine ⟨d, ?_⟩
  intro t ht
  obtain ⟨j, _, hj⟩ := ht.2
  rw [hc] at hj
  rcases hj.2.2 with he | ⟨u, v, hu, _, hu', _, _⟩
  · rcases Sym2.eq_iff.mp he with h | h
    · exact Or.inl h.1.symm
    · exact Or.inr h.2.symm
  · exfalso
    apply hu
    rcases hu' with rfl | rfl
    · exact onWall d rfl
    · exact onWall (T.oppSpoke d) (BulkTransport.Dual.edge_flip T d)

/-- A label of scaled diameter greater than `6 * ε * R` has a tagged
barycenter outside every closed disk of radius `3 * R`. -/
private theorem far_tag {T : PeriodicTriangulation} {l : T.Label} {ε β R : ℝ}
    (he : 0 < ε) (hl : large T ε β l) (hβ : ε * (6 * R) < β) (z : ℂ) :
    ∃ t ∈ T.taggedFaces l, 3 * R < ‖T.barycenter t - z‖ := by
  obtain ⟨S, hS, htags, hlarge⟩ := hl
  rw [← htags]
  by_contra hn
  have hnear (t : T.F) (ht : t ∈ S) : ‖T.barycenter t - z‖ ≤ 3 * R :=
    le_of_not_gt fun h => hn ⟨t, ht, h⟩
  have hd : T.finsetBaryDiam S hS ≤ 6 * R := by
    unfold PeriodicTriangulation.finsetBaryDiam
    apply Finset.sup'_le
    rintro ⟨t, u⟩ htu
    obtain ⟨ht, hu⟩ := Finset.mem_product.mp htu
    calc
      ‖T.barycenter t - T.barycenter u‖ =
          ‖(T.barycenter t - z) - (T.barycenter u - z)‖ := by
            congr 1
            ring
      _ ≤ 3 * R + 3 * R :=
        (norm_sub_le _ _).trans (add_le_add (hnear t ht) (hnear u hu))
      _ = 6 * R := by ring
  exact hβ.not_ge (hlarge.trans (mul_le_mul_of_nonneg_left hd he.le))

/-- Every active label above the diameter cutoff has a rim leaving
the closed disk of radius twice the patch radius. -/
theorem large_leaves {T : PeriodicTriangulation} (hrim : ComponentRimsStatement T)
    {β s ε : ℝ} (hs : 0 < s) (hb : 100*s < β) (he : 0 < ε)
    {p : Patch T} (hR : p.R = 6*s/ε)
    {ω : T.V → Bool} {l : T.Label} (ha : T.IsActiveLabel ω l) (hl : large T ε β l) :
    Leaves p ω l := by
  have hscale : ε * (6 * p.R) < β := by
    calc
      ε * (6 * p.R) = 6 * (p.R * ε) := by ring
      _ = 6 * (6 * s) := by rw [(eq_div_iff he.ne').mp hR]
      _ < β := by linarith only [hs, hb]
  have hd : T.dMax ≤ p.R := by
    linarith only [T.dMax_nonneg, p.edges, p.size]
  by_cases hc : ∃ t : T.F, ¬ T.vertexOnDualSet l.1 t ∧ ∃ j : Fin 3, (t, j) ∈ l.2
  · obtain ⟨c, P, hP, _⟩ := (hrim.1 ω l ha).1 hc
    obtain ⟨t, ht, hfar⟩ := far_tag he hl hscale p.x
    obtain ⟨i, j, hv, _⟩ := hP.2.2.2.2 t ht
    refine ⟨c, P, hP, T.triVerts t (j + 2), ?_, ?_⟩
    · rw [hv]
      exact List.getElem_mem i.isLt
    · have htri : ‖T.barycenter t - p.x‖ ≤
          ‖T.barycenter t - T.pos (T.triVerts t (j + 2))‖ +
          ‖T.pos (T.triVerts t (j + 2)) - p.x‖ := by
        simpa only [dist_eq_norm] using
          dist_triangle (T.barycenter t) (T.pos (T.triVerts t (j + 2))) p.x
      linarith only [htri, hfar, hd, barycenter_vertex_le T t (j + 2)]
  · obtain ⟨d, hfaces⟩ := isolated_tag_faces ha hc
    obtain ⟨t, ht, hfar⟩ :=
      far_tag he hl hscale (T.pos (T.triVerts d.1 (d.2 + 2)))
    have hnear : ‖T.barycenter t - T.pos (T.triVerts d.1 (d.2 + 2))‖ ≤ T.dMax := by
      rcases hfaces t ht with rfl | rfl
      · exact barycenter_vertex_le T d.1 (d.2 + 2)
      · rw [← (BulkTransport.Dual.opposite T d).1]
        exact barycenter_vertex_le T (T.oppSpoke d).1 ((T.oppSpoke d).2 + 1)
    exfalso
    linarith only [T.dMax_nonneg, hd, hnear, hfar]

end
end FixedChart
