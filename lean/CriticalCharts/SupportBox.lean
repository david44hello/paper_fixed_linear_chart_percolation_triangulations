module
public import BulkTransport.Defs
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section


/-! # Finite patches
Copyright (C) Dave Goel 2026--now. Licensed under Apache-2.0.
Version 1. Extracted from Coordinates, IndexBox, PatchCount and MaskBudget
in the second companion. Omitted the unrelated
mask estimates. Expanded the index abbreviation. -/

namespace BulkTransport

open Finset

/-- Count integer lattice indices in a box at a small positive scale. -/
theorem indexBox (B : ℝ) (hB : 0 ≤ B) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ h : ℝ, 0 < h → h ≤ 1 → ∃ s : Finset (ℤ × ℤ),
      (s.card : ℝ) ≤ C * h ^ (-2 : ℝ) ∧
      ∀ z : ℤ × ℤ, |(z.1 : ℝ)| ≤ B / h → |(z.2 : ℝ)| ≤ B / h → z ∈ s := by
  refine ⟨(2 * B + 3) ^ 2, by positivity, ?_⟩
  intro h hh hh'
  let K : ℤ := ⌈B / h⌉
  have hK : B / h ≤ (K : ℝ) := Int.le_ceil _
  have hK' : (K : ℝ) < B / h + 1 := Int.ceil_lt_add_one _
  have hk : 0 ≤ K := by
    have : (0 : ℝ) ≤ K := (div_nonneg hB hh.le).trans hK
    exact_mod_cast this
  refine ⟨Icc (-K) K ×ˢ Icc (-K) K, ?_, ?_⟩
  · have hcard : ((Icc (-K) K).card : ℝ) = 2 * (K : ℝ) + 1 := by
      rw [Int.card_Icc, ← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    have hside : 2 * (K : ℝ) + 1 ≤ (2 * B + 3) / h := by
      rw [le_div_iff₀ hh]
      have hl := (lt_div_iff₀ hh).mp (show (K : ℝ) - 1 < B / h by linarith)
      linarith
    rw [card_product, Nat.cast_mul, hcard, ← sq]
    refine (pow_le_pow_left₀ (by positivity) hside 2).trans_eq ?_
    rw [div_pow, Real.rpow_neg hh.le, Real.rpow_two, div_eq_mul_inv]
  · intro z ha hb
    have hm (a : ℤ) (ha : |(a : ℝ)| ≤ B/h) : a ∈ Icc (-K) K := by
      rw [mem_Icc]
      have hc := abs_le.mp (ha.trans hK)
      exact_mod_cast hc
    exact mem_product.mpr ⟨hm _ ha,hm _ hb⟩

end BulkTransport

namespace BulkTransport

open PercolationRSW
open scoped ComplexConjugate

noncomputable section

def period (T : PeriodicTriangulation) (d : ℤ × ℤ) :=
  (d.1 : ℂ) * T.v₁ + (d.2 : ℂ) * T.v₂

def areaFactor (T : PeriodicTriangulation) := |T.v₁.re * T.v₂.im - T.v₁.im * T.v₂.re|

def indexBound (T : PeriodicTriangulation) (x : ℂ) (R : ℝ) :=
  (3 * R + ‖x‖) * (‖T.v₁‖ + ‖T.v₂‖) / areaFactor T

theorem areaFactor_pos (T : PeriodicTriangulation) : 0 < areaFactor T :=
  abs_pos.mpr T.lattice_indep

theorem indexBound_nonneg (T : PeriodicTriangulation) (x : ℂ) {R : ℝ} (hR : 0 < R) :
    0 ≤ indexBound T x R :=
  div_nonneg (by positivity) (areaFactor_pos T).le

theorem coordinates (T : PeriodicTriangulation) (d : ℤ × ℤ) :
    |(d.1 : ℝ)| * areaFactor T ≤ ‖period T d‖ * ‖T.v₂‖ ∧
    |(d.2 : ℝ)| * areaFactor T ≤ ‖period T d‖ * ‖T.v₁‖ := by
  have h1 : (d.1 : ℝ) * (T.v₁.re * T.v₂.im - T.v₁.im * T.v₂.re) =
      (conj (period T d) * T.v₂).im := by
    simp [period]
    ring
  have h2 : (d.2 : ℝ) * (T.v₁.re * T.v₂.im - T.v₁.im * T.v₂.re) =
      (period T d * conj T.v₁).im := by
    simp [period]
    ring
  unfold areaFactor
  constructor
  · rw [← abs_mul,h1, ← Complex.norm_conj (period T d), ← norm_mul]
    exact Complex.abs_im_le_norm _
  · rw [← abs_mul,h2, ← Complex.norm_conj T.v₁, ← norm_mul]
    exact Complex.abs_im_le_norm _


end
end BulkTransport

namespace BulkTransport

open PercolationRSW Finset

noncomputable section

def sizeBound (T : PeriodicTriangulation) :=
  T.fundFaces.sup' T.fundFaces_nonempty fun t =>
    ‖T.triPos t 0‖ + ‖T.triPos t 1‖ + ‖T.triPos t 2‖

theorem fundamental_bound (T : PeriodicTriangulation) {t : T.F} (ht : t ∈ T.fundFaces)
    (i : Fin 3) : ‖T.triPos t i‖ ≤ sizeBound T := by
  have h := le_sup' (s := T.fundFaces)
    (f := fun t => ‖T.triPos t 0‖ + ‖T.triPos t 1‖ + ‖T.triPos t 2‖) ht
  refine le_trans ?_ h
  fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;>
    linarith [norm_nonneg (T.triPos t 0),norm_nonneg (T.triPos t 1),norm_nonneg (T.triPos t 2)]

theorem size_nonneg (T : PeriodicTriangulation) : 0 ≤ sizeBound T := by
  obtain ⟨t,ht⟩ := T.fundFaces_nonempty
  exact (norm_nonneg _).trans (fundamental_bound T ht 0)

theorem shifted_triangle (T : PeriodicTriangulation) {t : T.F} (ht : t ∈ T.fundFaces)
    (d : ℤ × ℤ) {z : ℂ} (hz : z ∈ closedTriangle (T.triPos (T.shiftF d t))) :
    ‖z - period T d‖ ≤ sizeBound T := by
  obtain ⟨a,b,c,ha,hb,hc,habc,he⟩ := hz
  have hv (i : Fin 3) : T.triPos (T.shiftF d t) i = T.triPos t i + period T d := by
    unfold PeriodicTriangulation.triPos period
    rw [T.shiftF_verts, T.shiftV_pos,add_assoc]
  have he' : z - period T d =
      (a : ℂ) * T.triPos t 0 + (b : ℂ) * T.triPos t 1 + (c : ℂ) * T.triPos t 2 := by
    rw [he,hv,hv,hv]
    have h : (a : ℂ) + b + c = 1 := by exact_mod_cast habc
    linear_combination period T d * h
  rw [he']
  have hw (r : ℝ) (hr : 0 ≤ r) (i : Fin 3) :
      ‖(r : ℂ) * T.triPos t i‖ ≤ r * sizeBound T := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left (fundamental_bound T ht i) hr
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (hw _ ha _) (hw _ hb _))) (hw _ hc _)).trans_eq ?_)
  rw [← add_mul,← add_mul,habc,one_mul]

theorem patch_box (T : PeriodicTriangulation) (x : ℂ) {R : ℝ} (hR : 0 < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ s : Finset T.F,
      (s.card : ℝ) ≤ B * ε ^ (-2 : ℝ) ∧ ∀ t : T.F, inPatch T ε x R t → t ∈ s := by
  let K := 6*R + ‖x‖ + sizeBound T
  let L := K * T.dLambda / areaFactor T
  have hn := size_nonneg T
  have hK : 0 < K := by unfold K; positivity
  have hL : 0 ≤ L := by
    unfold L PeriodicTriangulation.dLambda
    exact div_nonneg (by positivity) (areaFactor_pos T).le
  obtain ⟨B,hB,hbox⟩ := indexBox L hL
  refine ⟨B * T.fundFaces.card,by positivity,?_⟩
  intro ε he he'
  obtain ⟨u,hu,hcover⟩ := hbox ε he he'
  refine ⟨(u ×ˢ T.fundFaces).image (fun p => T.shiftF p.1 p.2),?_,?_⟩
  · refine (Nat.cast_le.mpr card_image_le).trans ?_
    rw [card_product,Nat.cast_mul,mul_right_comm B]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  · rintro t ⟨z,hz,hx⟩
    obtain ⟨⟨d,t₀⟩,⟨ht,ht'⟩,_⟩ := T.fundFaces_tile t
    change T.shiftF d t₀ = t at ht'
    subst t
    have hnorm : ε * ‖period T d‖ ≤ K := by
      have h1 := norm_le_norm_sub_add ((ε : ℂ) * z) x
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he] at h1
      have h2 := norm_le_norm_sub_add (period T d) z
      rw [norm_sub_rev] at h2
      have h3 := shifted_triangle T ht d hz
      unfold K
      nlinarith [mul_le_mul_of_nonneg_left (h2.trans
        (add_le_add h3 le_rfl)) he.le]
    have hl (a b : ℝ) (h : a * areaFactor T ≤ ‖period T d‖ * b) (hb : 0 ≤ b)
        (hb' : b ≤ T.dLambda) : a ≤ L / ε := by
      rw [le_div_iff₀ he]
      unfold L
      rw [le_div_iff₀ (areaFactor_pos T)]
      calc
        _ = ε * (a * areaFactor T) := by ring
        _ ≤ ε * (‖period T d‖ * b) := mul_le_mul_of_nonneg_left h he.le
        _ = ε * ‖period T d‖ * b := by ring
        _ ≤ _ := mul_le_mul hnorm hb' hb hK.le
    have hd := hcover d
      (hl _ _ (coordinates T d).1 (norm_nonneg _) (le_add_of_nonneg_left (norm_nonneg _)))
      (hl _ _ (coordinates T d).2 (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)))
    exact mem_image.mpr ⟨(d,t₀),mem_product.mpr ⟨hd,ht⟩,rfl⟩

end

end BulkTransport

namespace BulkTransport
open PercolationRSW
theorem bary_patch {T : PeriodicTriangulation} {ε : ℝ} {x : ℂ} {R : ℝ} {t : T.F}
    (h : (ε : ℂ) * T.barycenter t ∈ Metric.ball x (6 * R)) : inPatch T ε x R t := by
  refine ⟨T.barycenter t,?_,by rwa [Metric.mem_ball,dist_eq_norm] at h⟩
  refine ⟨1/3,1/3,1/3,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  unfold PeriodicTriangulation.barycenter triBarycenter
  push_cast
  ring


end BulkTransport
