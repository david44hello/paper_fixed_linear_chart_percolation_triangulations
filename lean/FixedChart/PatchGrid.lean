-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import PercolationRSW.PlanarGeometry

@[expose] public section

/-! # Deterministic subdivision of a patch

Normalize by the grid spacing `ρ * p.R / 5`. The resulting grid consists
of the half-open unit squares meeting the open disk of radius `1 / ρ`.
Its enumeration and coloring depend only on `ρ`.
-/

set_option autoImplicit false

open PercolationRSW
open scoped Classical

namespace FixedChart
noncomputable section
namespace Grid

variable {T : PeriodicTriangulation} {ρ : ℝ}

/-! ## The normalized grid -/

/-- The half-open unit square containing `z`. -/
def address (z : ℂ) : ℤ × ℤ :=
  (⌊z.re⌋, ⌊z.im⌋)

/-- The center of a unit square. -/
def mid (k : ℤ × ℤ) : ℂ :=
  ⟨(k.1 : ℝ) + 1 / 2, (k.2 : ℝ) + 1 / 2⟩

private theorem coord_sq (u : ℝ) :
    (u - ((⌊u⌋ : ℝ) + 1 / 2)) ^ 2 ≤ 1 / 4 := by
  have h := mul_nonneg (sub_nonneg.mpr (Int.floor_le u))
    (sub_nonneg.mpr (Int.lt_floor_add_one u).le)
  nlinarith only [h]

theorem near_mid (z : ℂ) : ‖z - mid (address z)‖ < 1 := by
  have hsq : ‖z - mid (address z)‖ ^ 2 ≤ 1 / 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, mid, address]
    nlinarith only [coord_sq z.re, coord_sq z.im]
  nlinarith [norm_nonneg (z - mid (address z))]

/-- All squares meeting the normalized parent ball, including squares
whose eventual restrictions of the weights happen to vanish. -/
def cells (ρ : ℝ) : Finset (ℤ × ℤ) :=
  let K : ℤ := ⌈1 / ρ + 1⌉
  ((Finset.Icc (-K) K) ×ˢ (Finset.Icc (-K) K)).filter
    (fun k => ∃ z : ℂ, ‖z‖ < 1 / ρ ∧ address z = k)

private theorem floor_mem {B u : ℝ} (hu : |u| < B) :
    ⌊u⌋ ∈ Finset.Icc (-⌈B + 1⌉) ⌈B + 1⌉ := by
  rw [Finset.mem_Icc]
  obtain ⟨hl, hr⟩ := abs_lt.mp hu
  have hlo : -(⌈B + 1⌉ : ℝ) ≤ (⌊u⌋ : ℝ) := by
    linarith only [hl, Int.le_ceil (B + 1), Int.lt_floor_add_one u]
  have hhi : (⌊u⌋ : ℝ) ≤ (⌈B + 1⌉ : ℝ) := by
    linarith only [hr, Int.le_ceil (B + 1), Int.floor_le u]
  constructor
  · exact_mod_cast hlo
  · exact_mod_cast hhi

theorem address_mem {z : ℂ} (hz : ‖z‖ < 1 / ρ) :
    address z ∈ cells ρ := by
  unfold cells
  refine Finset.mem_filter.mpr ⟨?_, z, hz, rfl⟩
  exact Finset.mem_product.mpr
    ⟨floor_mem ((Complex.abs_re_le_norm z).trans_lt hz),
      floor_mem ((Complex.abs_im_le_norm z).trans_lt hz)⟩

theorem mid_bound {k : ℤ × ℤ} (hk : k ∈ cells ρ) :
    ‖mid k‖ ≤ 1 / ρ + 1 := by
  unfold cells at hk
  obtain ⟨_, z, hz, rfl⟩ := Finset.mem_filter.mp hk
  have h := norm_add_le (mid (address z) - z) z
  rw [sub_add_cancel, norm_sub_rev] at h
  linarith only [h, hz, near_mid z]

/-- The uniform number of children. -/
def count (ρ : ℝ) : ℕ :=
  Fintype.card ↥(cells ρ)

theorem count_pos (hρ : 0 < ρ) : 0 < count ρ := by
  have hz : ‖(0 : ℂ)‖ < 1 / ρ := by
    rw [norm_zero]
    positivity
  unfold count
  exact Fintype.card_pos_iff.mpr ⟨⟨address 0, address_mem hz⟩⟩

def cellEquiv (ρ : ℝ) : Fin (count ρ) ≃ ↥(cells ρ) :=
  (Fintype.equivFin ↥(cells ρ)).symm

def coord (ρ : ℝ) (i : Fin (count ρ)) : ℤ × ℤ :=
  (cellEquiv ρ i).val

theorem coord_mem (ρ : ℝ) (i : Fin (count ρ)) :
    coord ρ i ∈ cells ρ :=
  (cellEquiv ρ i).property

theorem coord_injective (ρ : ℝ) : Function.Injective (coord ρ) := by
  intro i j hij
  exact (cellEquiv ρ).injective (Subtype.ext hij)

theorem exists_coord {k : ℤ × ℤ} (hk : k ∈ cells ρ) :
    ∃ i : Fin (count ρ), k = coord ρ i := by
  obtain ⟨i, hi⟩ := (cellEquiv ρ).surjective ⟨k, hk⟩
  exact ⟨i, (congrArg Subtype.val hi).symm⟩

/-! ## The four hundred colors -/

/-- Integer residues, including those of negative coordinates. -/
def residue (a : ℤ) : Fin 20 :=
  ⟨(a % 20).toNat, by omega⟩

def color (ρ : ℝ) (i : Fin (count ρ)) : Fin 20 × Fin 20 :=
  (residue (coord ρ i).1, residue (coord ρ i).2)

private theorem residue_gap {a b : ℤ} (hne : a ≠ b)
    (he : residue a = residue b) :
    (20 : ℝ) ≤ |((a : ℝ) + 1 / 2) - ((b : ℝ) + 1 / 2)| := by
  have hv : (a % 20).toNat = (b % 20).toNat := congrArg Fin.val he
  have hg : 20 ≤ a - b ∨ 20 ≤ b - a := by omega
  have hsub : ((a : ℝ) + 1 / 2) - ((b : ℝ) + 1 / 2) =
      (a : ℝ) - (b : ℝ) := by ring
  rw [hsub]
  rcases hg with hg | hg
  · refine le_trans ?_ (le_abs_self _)
    exact_mod_cast hg
  · rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    exact_mod_cast hg

/-- Distinct squares of the same color have centers separated by at
least twenty grid spacings. -/
theorem mid_separated {i j : Fin (count ρ)} (hne : i ≠ j)
    (hc : color ρ i = color ρ j) :
    (20 : ℝ) ≤ ‖mid (coord ρ i) - mid (coord ρ j)‖ := by
  have hk : coord ρ i ≠ coord ρ j :=
    fun he => hne (coord_injective ρ he)
  by_cases hx : (coord ρ i).1 = (coord ρ j).1
  · have hy : (coord ρ i).2 ≠ (coord ρ j).2 :=
      fun he => hk (Prod.ext hx he)
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im]
    exact residue_gap hy (congrArg Prod.snd hc)
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re]
    exact residue_gap hx (congrArg Prod.fst hc)

/-! ## Realization in a parent patch -/

def side (ρ : ℝ) (p : Patch T) : ℝ :=
  ρ * p.R / 5

theorem side_pos (p : Patch T) (h : 100 * p.d ≤ ρ * p.R) :
    0 < side ρ p := by
  have hd : 0 < p.d := lt_of_lt_of_le T.dMax_pos p.edges
  unfold side
  linarith only [hd, h]

private theorem side_identity (hρ : 0 < ρ) (p : Patch T) :
    1 / ρ * side ρ p = p.R / 5 := by
  unfold side
  rw [← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hρ.ne', one_mul]

def center (ρ : ℝ) (p : Patch T) (i : Fin (count ρ)) : ℂ :=
  p.x + mid (coord ρ i) * (side ρ p : ℂ)

/-- Assign a face by the floors of its two coordinates relative to
the parent center, measured in units of the grid spacing. -/
def key (ρ : ℝ) (p : Patch T) (t : T.F) : ℤ × ℤ :=
  address ((T.barycenter t - p.x) / (side ρ p : ℂ))

theorem key_mem (hρ : 0 < ρ) (p : Patch T)
    (h : 100 * p.d ≤ ρ * p.R) {t : T.F} (ht : t ∈ p.w.support) :
    key ρ p t ∈ cells ρ := by
  have hs := side_pos p h
  unfold key
  apply address_mem
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le,
    div_lt_iff₀ hs, side_identity hρ p]
  exact p.inside t ht

theorem center_bound (hρ : 0 < ρ) (p : Patch T)
    (h : 100 * p.d ≤ ρ * p.R) (i : Fin (count ρ)) :
    ‖center ρ p i - p.x‖ ≤ p.R / 5 + ρ * p.R / 5 := by
  have hs := side_pos p h
  have hm := mid_bound (coord_mem ρ i)
  have he : center ρ p i - p.x =
      mid (coord ρ i) * (side ρ p : ℂ) := by
    unfold center
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  change ‖mid (coord ρ i)‖ * side ρ p ≤ p.R / 5 + side ρ p
  calc
    _ ≤ (1 / ρ + 1) * side ρ p :=
      mul_le_mul_of_nonneg_right hm hs.le
    _ = _ := by rw [add_mul, one_mul, side_identity hρ p]

theorem barycenter_near (p : Patch T) (h : 100 * p.d ≤ ρ * p.R)
    (i : Fin (count ρ)) (t : T.F) (ht : key ρ p t = coord ρ i) :
    ‖T.barycenter t - center ρ p i‖ < ρ * p.R / 5 := by
  have hs := side_pos p h
  have hs' : (side ρ p : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  let z := (T.barycenter t - p.x) / (side ρ p : ℂ)
  have hz : z * (side ρ p : ℂ) = T.barycenter t - p.x :=
    div_mul_cancel₀ _ hs'
  have he : T.barycenter t - center ρ p i =
      (z - mid (key ρ p t)) * (side ρ p : ℂ) := by
    rw [center, ht, sub_mul, hz]
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  exact (mul_lt_mul_of_pos_right (near_mid z) hs).trans_eq (one_mul _)

/-- Restriction to a single square, extended by zero. -/
def weights (ρ : ℝ) (p : Patch T) (i : Fin (count ρ)) : T.F →₀ ℂ :=
  ⟨p.w.support.filter (fun t => key ρ p t = coord ρ i),
    fun t => if key ρ p t = coord ρ i then p.w t else 0,
    by
      intro t
      by_cases ht : key ρ p t = coord ρ i <;>
        simp [ht, Finsupp.mem_support_iff]⟩

theorem mem_weights (ρ : ℝ) (p : Patch T) (i : Fin (count ρ)) (t : T.F) :
    t ∈ (weights ρ p i).support ↔
      t ∈ p.w.support ∧ key ρ p t = coord ρ i := by
  change t ∈ p.w.support.filter (fun u => key ρ p u = coord ρ i) ↔ _
  rw [Finset.mem_filter]

/-- The patch associated to a grid square. -/
def child (p : Patch T) (h : 100 * p.d ≤ ρ * p.R)
    (i : Fin (count ρ)) : Patch T where
  d := p.d
  x := center ρ p i
  R := ρ * p.R
  w := weights ρ p i
  edges := p.edges
  size := h
  inside := by
    intro t ht
    exact barycenter_near p h i t ((mem_weights ρ p i t).mp ht).2

theorem child_d (p : Patch T) (h : 100 * p.d ≤ ρ * p.R)
    (i : Fin (count ρ)) : (child p h i).d = p.d := rfl

theorem child_R (p : Patch T) (h : 100 * p.d ≤ ρ * p.R)
    (i : Fin (count ρ)) : (child p h i).R = ρ * p.R := rfl

theorem child_center_le (hρ : 0 < ρ) (p : Patch T)
    (h : 100 * p.d ≤ ρ * p.R) (i : Fin (count ρ)) :
    ‖(child p h i).x - p.x‖ ≤ p.R / 5 + ρ * p.R / 5 :=
  center_bound hρ p h i

theorem child_apply (p : Patch T) (h : 100 * p.d ≤ ρ * p.R)
    (i : Fin (count ρ)) (t : T.F) :
    (child p h i).w t =
      if key ρ p t = coord ρ i then p.w t else 0 := rfl

theorem mem_child_support (p : Patch T) (h : 100 * p.d ≤ ρ * p.R)
    (i : Fin (count ρ)) (t : T.F) :
    t ∈ (child p h i).w.support ↔
      t ∈ p.w.support ∧ key ρ p t = coord ρ i :=
  mem_weights ρ p i t

/-! ## Partition of the weights and the budget -/

theorem support_disjoint (p : Patch T) (h : 100 * p.d ≤ ρ * p.R) :
    Pairwise (fun i j : Fin (count ρ) =>
      Disjoint (child p h i).w.support (child p h j).w.support) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro t hi hj
  have hi' := ((mem_child_support p h i t).mp hi).2
  have hj' := ((mem_child_support p h j t).mp hj).2
  exact hij (coord_injective ρ (hi'.symm.trans hj'))

/-- At any face, at most one restriction is nonzero. Consequently
every function of the weight vanishing at zero sums exactly. -/
theorem sum_child_apply {A : Type*} [AddCommMonoid A]
    (hρ : 0 < ρ) (p : Patch T) (h : 100 * p.d ≤ ρ * p.R)
    (f : ℂ → A) (hf : f 0 = 0) (t : T.F) :
    ∑ i : Fin (count ρ), f ((child p h i).w t) = f (p.w t) := by
  by_cases ht : p.w t = 0
  · simp [child_apply, ht, hf]
  · obtain ⟨i, hi⟩ :=
      exists_coord (key_mem hρ p h (Finsupp.mem_support_iff.mpr ht))
    rw [Finset.sum_eq_single i]
    · rw [child_apply, ite_eq_left hi]
    · intro j _ hji
      have hne : key ρ p t ≠ coord ρ j := by
        intro hj
        exact hji (coord_injective ρ (hj.symm.trans hi))
      rw [child_apply, ite_eq_right hne, hf]
    · intro hi'
      exact (hi' (Finset.mem_univ i)).elim

theorem sum_weights (hρ : 0 < ρ) (p : Patch T)
    (h : 100 * p.d ≤ ρ * p.R) (t : T.F) :
    ∑ i : Fin (count ρ), (child p h i).w t = p.w t :=
  sum_child_apply hρ p h (fun z => z) rfl t

theorem sum_budget (hρ : 0 < ρ) (p : Patch T)
    (h : 100 * p.d ≤ ρ * p.R) :
    ∑ i : Fin (count ρ), budget (child p h i) = budget p := by
  calc
    ∑ i : Fin (count ρ), budget (child p h i) =
        ∑ i : Fin (count ρ), ∑ t ∈ p.w.support,
          ‖(child p h i).w t‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold budget
      apply Finset.sum_subset
      · intro t ht
        exact ((mem_child_support p h i t).mp ht).1
      · intro t _ ht
        have hz : (child p h i).w t = 0 := by
          by_contra hn
          exact ht (Finsupp.mem_support_iff.mpr hn)
        simp [hz]
    _ = budget p := by
      rw [Finset.sum_comm]
      unfold budget
      refine Finset.sum_congr rfl fun t _ => ?_
      exact sum_child_apply hρ p h (fun z => ‖z‖ ^ 2) (by simp) t

/-! ## Geometry of the frozen disks -/

theorem center_separated (p : Patch T) (h : 100 * p.d ≤ ρ * p.R)
    {i j : Fin (count ρ)} (hne : i ≠ j) (hc : color ρ i = color ρ j) :
    20 * side ρ p ≤ dist (child p h i).x (child p h j).x := by
  have hs := side_pos p h
  have he : center ρ p i - center ρ p j =
      (mid (coord ρ i) - mid (coord ρ j)) * (side ρ p : ℂ) := by
    unfold center
    ring
  change 20 * side ρ p ≤ dist (center ρ p i) (center ρ p j)
  rw [dist_eq_norm, he, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hs.le]
  exact mul_le_mul_of_nonneg_right (mid_separated hne hc) hs.le

theorem disks_disjoint (p : Patch T) (h : 100 * p.d ≤ ρ * p.R)
    {i j : Fin (count ρ)} (hne : i ≠ j) (hc : color ρ i = color ρ j) :
    Disjoint
      (Metric.closedBall (child p h i).x ((child p h i).R + 3 * p.d))
      (Metric.closedBall (child p h j).x ((child p h j).R + 3 * p.d)) := by
  have hsep := center_separated p h hne hc
  have hs := side_pos p h
  rw [Set.disjoint_left]
  intro z hi hj
  rw [Metric.mem_closedBall, dist_comm, child_R] at hi
  rw [Metric.mem_closedBall, child_R] at hj
  have hle := (dist_triangle (child p h i).x z (child p h j).x).trans
    (add_le_add hi hj)
  unfold side at hsep hs
  linarith only [hsep, hle, hs, h]

/-- The upper bound on the subdivision ratio puts every frozen child
disk inside the inner third of the parent disk. -/
theorem child_closedBall_subset (hρ : 0 < ρ) (hsmall : ρ < 1 / 20)
    (p : Patch T) (h : 100 * p.d ≤ ρ * p.R) (i : Fin (count ρ)) :
    Metric.closedBall (child p h i).x ((child p h i).R + 3 * p.d) ⊆
      Metric.ball p.x (p.R / 3) := by
  have hd : 0 < p.d := lt_of_lt_of_le T.dMax_pos p.edges
  have hR : 0 < p.R := by linarith only [hd, p.size]
  have hr := mul_lt_mul_of_pos_right hsmall hR
  have hx := child_center_le hρ p h i
  rw [← dist_eq_norm] at hx
  intro z hz
  rw [Metric.mem_closedBall, child_R] at hz
  rw [Metric.mem_ball]
  have hle := (dist_triangle z (child p h i).x p.x).trans (add_le_add hz hx)
  linarith only [hle, h, hr, hR]

/-! ## Uniform subdivision theorem -/

/-- A deterministic subdivision with a uniform number of children
and four hundred colors. Both the number and the coloring are fixed
before the triangulation, parent patch and weights are supplied. -/
theorem exists_subdivision (hρ : 0 < ρ) (hsmall : ρ < 1 / 20) :
    ∃ m : ℕ, 0 < m ∧
      ∃ χ : Fin m → Fin 20 × Fin 20,
        ∀ (T : PeriodicTriangulation) (p : Patch T),
          100 * p.d ≤ ρ * p.R →
          ∃ c : Fin m → Patch T,
            (∀ i, (c i).d = p.d ∧
              (c i).R = ρ * p.R ∧
              ‖(c i).x - p.x‖ ≤ p.R / 5 + ρ * p.R / 5) ∧
            (∀ t, ∑ i, (c i).w t = p.w t) ∧
            Pairwise (fun i j => Disjoint (c i).w.support (c j).w.support) ∧
            (∑ i, budget (c i)) = budget p ∧
            (∀ i, Metric.closedBall (c i).x ((c i).R + 3 * p.d) ⊆
              Metric.ball p.x (p.R / 3)) ∧
            (∀ i j, i ≠ j → χ i = χ j →
              Disjoint
                (Metric.closedBall (c i).x ((c i).R + 3 * p.d))
                (Metric.closedBall (c j).x ((c j).R + 3 * p.d))) := by
  refine ⟨count ρ, count_pos hρ, color ρ, ?_⟩
  intro T p h
  refine ⟨child p h, ?_, sum_weights hρ p h, support_disjoint p h,
    sum_budget hρ p h, child_closedBall_subset hρ hsmall p h, ?_⟩
  · intro i
    exact ⟨child_d p h i, child_R p h i, child_center_le hρ p h i⟩
  · intro i j hij hc
    exact disks_disjoint p h hij hc

end Grid
end
end FixedChart
