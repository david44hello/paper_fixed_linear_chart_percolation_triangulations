-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import FixedChart.Quad
public import FixedChart.Defs
public import CriticalCharts.SupportBox

@[expose] public section

/-! # Closedness of the black barycentric tiles
Version 1. -/

set_option autoImplicit false

open PercolationRSW CriticalCharts
open scoped Classical ComplexConjugate

namespace FixedChart
noncomputable section

/-- A closed triangle is the continuous image of the compact simplex
of barycentric coordinates. -/
private theorem tiles_triangle_closed (w : Fin 3 → ℂ) :
    IsClosed (closedTriangle w) := by
  let I : Set ℝ := Set.Icc 0 1
  let K : Set (ℝ × ℝ × ℝ) :=
    (I ×ˢ (I ×ˢ I)) ∩ {p | p.1 + p.2.1 + p.2.2 = 1}
  let g (p : ℝ × ℝ × ℝ) :=
    (p.1 : ℂ) * w 0 + (p.2.1 : ℂ) * w 1 + (p.2.2 : ℂ) * w 2
  have hI : IsCompact I := isCompact_Icc
  have hplane : IsClosed {p : ℝ × ℝ × ℝ | p.1 + p.2.1 + p.2.2 = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have hK : IsCompact K :=
    (hI.prod (hI.prod hI)).inter_right hplane
  have hg : Continuous g := by
    unfold g
    fun_prop
  have he : closedTriangle w = g '' K := by
    ext z
    constructor
    · rintro ⟨a, b, c, ha, hb, hc, hs, hz⟩
      have ha' : a ∈ I := ⟨ha, by linarith⟩
      have hb' : b ∈ I := ⟨hb, by linarith⟩
      have hc' : c ∈ I := ⟨hc, by linarith⟩
      exact ⟨(a, b, c), ⟨⟨ha', hb', hc'⟩, hs⟩, hz.symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, p.2.1, p.2.2, hp.1.1.1, hp.1.2.1.1,
        hp.1.2.2.1, hp.2, rfl⟩
  rw [he]
  exact (hK.image hg).isClosed

/-- A closed disk containing the three vertices contains their triangle. -/
private theorem tiles_triangle_bound {x y z p w : ℂ} {D : ℝ}
    (hp : p ∈ closedTriangle ![x, y, z])
    (hx : ‖x - w‖ ≤ D) (hy : ‖y - w‖ ≤ D) (hz : ‖z - w‖ ≤ D) :
    ‖p - w‖ ≤ D := by
  obtain ⟨a, b, c, ha, hb, hc, hs, he⟩ := hp
  change p = (a : ℂ) * x + (b : ℂ) * y + (c : ℂ) * z at he
  have hs' : (a : ℂ) + b + c = 1 := by exact_mod_cast hs
  have he' : p - w =
      (a : ℂ) * (x - w) + (b : ℂ) * (y - w) + (c : ℂ) * (z - w) := by
    rw [he]
    linear_combination w * hs'
  have hw (r : ℝ) (hr : 0 ≤ r) (v : ℂ) (hv : ‖v - w‖ ≤ D) :
      ‖(r : ℂ) * (v - w)‖ ≤ r * D := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hv hr
  rw [he']
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (hw _ ha _ hx) (hw _ hb _ hy))) (hw _ hc _ hz)).trans_eq ?_)
  rw [← add_mul, ← add_mul, hs, one_mul]

private theorem tiles_finite_closed {ι : Type} (s : Finset ι) (A : ι → Set ℂ)
    (hA : ∀ i, IsClosed (A i)) :
    IsClosed {z : ℂ | ∃ i ∈ s, z ∈ A i} := by
  have he : {z : ℂ | ∃ i ∈ s, z ∈ A i} = ⋃ i : ↥s, A i.val := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi, hz⟩
      exact ⟨⟨i, hi⟩, hz⟩
    · rintro ⟨i, hz⟩
      exact ⟨i.val, i.property, hz⟩
  rw [he]
  exact isClosed_iUnion_of_finite (fun i : ↥s => hA i.val)

/-- The black corner triangles belonging to one spoke of an actual face. -/
private def tilePiece (T : PeriodicTriangulation) (X : T.V → ℂ)
    (ω : T.V → Bool) (e : Spoke T) : Set ℂ :=
  {z | ∃ v, (v = CriticalCharts.first T e ∨ v = CriticalCharts.last T e) ∧
    ω v = true ∧ z ∈ closedTriangle
      ![X v, mid T X e, triBarycenter (X ∘ T.triVerts e.1)]}

private theorem tilePiece_closed (T : PeriodicTriangulation) (X : T.V → ℂ)
    (ω : T.V → Bool) (e : Spoke T) :
    IsClosed (tilePiece T X ω e) := by
  let V := ({CriticalCharts.first T e, CriticalCharts.last T e} : Finset T.V).filter
    (fun v => ω v = true)
  let A (v : T.V) := closedTriangle
    ![X v, mid T X e, triBarycenter (X ∘ T.triVerts e.1)]
  have he : tilePiece T X ω e = {z : ℂ | ∃ v ∈ V, z ∈ A v} := by
    ext z
    simp only [tilePiece, Set.mem_ofPred_eq, V, Finset.mem_filter,
      Finset.mem_insert, Finset.mem_singleton, A, and_assoc]
  rw [he]
  exact tiles_finite_closed V A (fun _ => tiles_triangle_closed _)

/-- The two norm bounds for the scaled real-linear chart. -/
private theorem tiles_chart_bounds {ε : ℝ} (hε : 0 < ε) (μ z : ℂ) :
    (1 - ‖μ‖) * ε * ‖z‖ ≤ ‖CriticalCharts.chart μ ((ε : ℂ) * z)‖ ∧
    ‖CriticalCharts.chart μ ((ε : ℂ) * z)‖ ≤ (1 + ‖μ‖) * ε * ‖z‖ := by
  have hb (u : ℂ) :
      (1 - ‖μ‖) * ‖u‖ ≤ ‖CriticalCharts.chart μ u‖ ∧
      ‖CriticalCharts.chart μ u‖ ≤ (1 + ‖μ‖) * ‖u‖ := by
    have hl := norm_le_norm_sub_add u (-(μ * conj u))
    rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_conj] at hl
    have hu := norm_add_le u (μ * conj u)
    rw [norm_mul, Complex.norm_conj] at hu
    unfold CriticalCharts.chart
    constructor <;> linarith only [hl, hu]
  simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε.le, mul_assoc]
    using hb ((ε : ℂ) * z)

/-- A point of a corner triangle bounds the unscaled position of the
zeroth vertex of its face. The bound is uniform over all plane faces. -/
private theorem tilePiece_bound (T : PeriodicTriangulation) {ε : ℝ}
    (hε : 0 < ε) (μ : ℂ) (ω : T.V → Bool) (e : Spoke T) {z : ℂ}
    (hz : z ∈ tilePiece T (CriticalCharts.embedding T ε μ) ω e) :
    (1 - ‖μ‖) * ε * ‖T.triPos e.1 0‖ ≤
      (1 + ‖μ‖) * ε * T.dMax + ‖z‖ := by
  obtain ⟨v, hv, _, hz⟩ := hz
  let X := CriticalCharts.embedding T ε μ
  let w := X (T.triVerts e.1 0)
  let u (i : Fin 3) := X (T.triVerts e.1 i) - w
  let D := (1 + ‖μ‖) * ε * T.dMax
  have hu (i : Fin 3) : ‖u i‖ ≤ D := by
    have he : u i = CriticalCharts.chart μ
        ((ε : ℂ) * (T.pos (T.triVerts e.1 i) - T.pos (T.triVerts e.1 0))) := by
      simp only [u, w, X, CriticalCharts.embedding, CriticalCharts.chart,
        mul_sub, map_sub]
      ring
    rw [he]
    refine (tiles_chart_bounds hε μ _).2.trans ?_
    exact mul_le_mul_of_nonneg_left (T.tri_vertex_dist_le_dMax e.1 i 0)
      (by positivity)
  change z ∈ closedTriangle
    ![X v, mid T X e, triBarycenter (X ∘ T.triVerts e.1)] at hz
  have hw : ‖z - w‖ ≤ D := by
    refine tiles_triangle_bound hz ?_ ?_ ?_
    · rcases hv with rfl | rfl
      · exact hu (e.2 + 1)
      · exact hu (e.2 + 2)
    · have he : mid T X e - w = (u (e.2 + 1) + u (e.2 + 2)) / 2 := by
        simp only [mid, CriticalCharts.first, CriticalCharts.last, u]
        ring
      rw [he, norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      linarith only [hu (e.2 + 1), hu (e.2 + 2),
        norm_add_le (u (e.2 + 1)) (u (e.2 + 2))]
    · have he : triBarycenter (X ∘ T.triVerts e.1) - w =
          (u 0 + u 1 + u 2) / 3 := by
        simp only [triBarycenter, Function.comp_apply, u]
        ring
      rw [he, norm_div, show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num]
      linarith only [hu 0, hu 1, hu 2, norm_add_le (u 0) (u 1),
        norm_add_le (u 0 + u 1) (u 2)]
  have hl : (1 - ‖μ‖) * ε * ‖T.triPos e.1 0‖ ≤ ‖w‖ :=
    (tiles_chart_bounds hε μ (T.triPos e.1 0)).1
  have hnear := norm_le_norm_sub_add w z
  rw [norm_sub_rev] at hnear
  exact hl.trans (hnear.trans (add_le_add hw le_rfl))

/-- The black barycentric tiles form a locally finite union of closed
triangles in every nonsingular scaled chart. -/
theorem tiles_closed (T : PeriodicTriangulation) (ε : ℝ) (hε : 0 < ε)
    (μ : ℂ) (hμ : ‖μ‖ < 1) (ω : T.V → Bool) :
    IsClosed (CriticalCharts.blackTiles T (CriticalCharts.embedding T ε μ) ω) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  change x ∉ CriticalCharts.blackTiles T (CriticalCharts.embedding T ε μ) ω at hx
  let D := (1 + ‖μ‖) * ε * T.dMax
  let k := (1 - ‖μ‖) * ε
  have hk : 0 < k := mul_pos (sub_pos.mpr hμ) hε
  have hD : 0 ≤ D :=
    mul_nonneg (by positivity) T.dMax_nonneg
  let R := (D + (‖x‖ + 1)) / k
  have hR : 0 < R :=
    div_pos (add_pos_of_nonneg_of_pos hD (by positivity)) hk
  -- Apply the plane-face bound at unit spacing after undoing the chart.
  obtain ⟨_, _, hbox⟩ := BulkTransport.patch_box T 0 hR
  obtain ⟨s, _, hs⟩ := hbox 1 zero_lt_one le_rfl
  let E : Finset (Spoke T) := s ×ˢ (Finset.univ : Finset (Fin 3))
  let P := tilePiece T (CriticalCharts.embedding T ε μ) ω
  let A := {z : ℂ | ∃ e ∈ E, z ∈ P e}
  have hA : IsClosed A :=
    tiles_finite_closed E P (tilePiece_closed T (CriticalCharts.embedding T ε μ) ω)
  have hxA : x ∉ A := by
    rintro ⟨e, _, he⟩
    exact hx ⟨e, he⟩
  have ho : IsOpen {z : ℂ | ‖z‖ < ‖x‖ + 1} :=
    isOpen_lt continuous_norm continuous_const
  have hxlt : ‖x‖ < ‖x‖ + 1 := by linarith
  refine ⟨_, ?_, ho.inter hA.isOpen_compl, hxlt, hxA⟩
  intro z hz
  have hnorm : ‖z‖ < ‖x‖ + 1 := hz.1
  have hout : z ∉ A := hz.2
  change z ∉ CriticalCharts.blackTiles T (CriticalCharts.embedding T ε μ) ω
  rintro ⟨e, he⟩
  have hb : k * ‖T.triPos e.1 0‖ ≤ D + ‖z‖ :=
    tilePiece_bound T hε μ ω e (z := z) he
  have ht : ‖T.triPos e.1 0‖ < R := by
    unfold R
    rw [lt_div_iff₀ hk, mul_comm _ k]
    linarith only [hb, hnorm]
  have hface : e.1 ∈ s := by
    apply hs
    refine ⟨T.triPos e.1 0, ?_, ?_⟩
    · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num,
        by norm_num, by simp⟩
    · simp only [Complex.ofReal_one, one_mul, sub_zero]
      linarith only [ht, hR]
  exact hout ⟨e, Finset.mem_product.mpr ⟨hface, Finset.mem_univ _⟩, he⟩

theorem quad_membership (T : PeriodicTriangulation) (ε : ℝ) (hε : 0 < ε)
    (μ : ℂ) (hμ : ‖μ‖ < 1) (ω : T.V → Bool) :
    crossed T (CriticalCharts.embedding T ε μ) ω ∈ quadSpace :=
  Quads.crossed_mem (tiles_closed T ε hε μ hμ ω)

end
end FixedChart
