-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import Mathlib

@[expose] public section

open Filter MeasureTheory
open scoped Topology BigOperators Classical
namespace FixedChart
noncomputable section

/-- On a single class of mutually disjoint disks, the coefficient of the
pure powers is uniform in the number of disks. -/
theorem class_power {n m q : ℕ} (hq : 0 < q)
    (s : Finset (Fin n)) (hs : s.card ≤ m) (u : Fin n → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) :
    (∑ i ∈ s, u i) ^ (2*q) ≤ (2 : ℝ) ^ (2*q) * ∑ i ∈ s, (u i) ^ (2*q) +
      (2 * (m : ℝ)^2) ^ (2*q) *
        ∑ ij ∈ (s ×ˢ s).filter (fun ij => ij.1 < ij.2), (u ij.1 * u ij.2) ^ q := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [ne_of_gt hq]
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image s u hne
  let S := ∑ k ∈ s, u k
  have hS : 0 ≤ S := Finset.sum_nonneg hu
  have hui := hu i hi
  let pairs := (s ×ˢ s).filter (fun ij => ij.1 < ij.2)
  have hpairs : ∀ z ∈ pairs, 0 ≤ (u z.1 * u z.2) ^ q := by
    intro z hz
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
    exact pow_nonneg (mul_nonneg (hu _ hl) (hu _ hr)) _
  by_cases h : S ≤ 2 * u i
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (Finset.sum_nonneg hpairs))
    have hb := pow_le_pow_left₀ hS h (2*q)
    rw [mul_pow] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => (u j)^(2*q)) (fun j hj => pow_nonneg (hu j hj) _) hi)
      (by positivity))
  have hsum : S ≤ (m : ℝ) * u i := by
    refine (Finset.sum_le_sum hmax).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hui
  have hm : 1 ≤ (m : ℝ) := by exact_mod_cast (hne.card_pos.trans_le hs)
  have hex : ∃ j ∈ s.erase i, u i < (m : ℝ) * u j := by
    by_contra! hn
    have hle := Finset.sum_le_sum hn
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hle
    have hc : ((s.erase i).card : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.erase_subset i s)).trans hs
    have h' := le_of_mul_le_mul_left (hle.trans (mul_le_mul_of_nonneg_right hc hui))
      (by linarith : 0 < (m : ℝ))
    exact h (by unfold S; linarith [Finset.add_sum_erase s u hi])
  obtain ⟨j,hj,hj'⟩ := hex
  obtain ⟨hne',hjs⟩ := Finset.mem_erase.mp hj
  have huj := hu j hjs
  have hprod : (u i * u j)^q ≤ ∑ z ∈ pairs, (u z.1 * u z.2)^q := by
    rcases lt_or_gt_of_ne hne' with hji | hij
    · rw [mul_comm (u i)]
      exact Finset.single_le_sum hpairs (show (j,i) ∈ pairs by simp [pairs,hi,hjs,hji])
    · exact Finset.single_le_sum hpairs (show (i,j) ∈ pairs by simp [pairs,hi,hjs,hij])
  have hsq : S^2 ≤ (2 * (m : ℝ)^2)^2 * (u i * u j) := by
    calc
      _ ≤ ((m : ℝ) * u i)^2 := pow_le_pow_left₀ hS hsum _
      _ = ((m : ℝ)^2 * u i) * u i := by ring
      _ ≤ ((m : ℝ)^2 * u i) * (m * u j) := mul_le_mul_of_nonneg_left hj'.le (by positivity)
      _ = ((m : ℝ)^3) * (u i * u j) := by ring
      _ ≤ (2 * (m : ℝ)^2)^2 * (u i * u j) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hui huj)
        have h3 := pow_le_pow_right₀ hm (show 3 ≤ 4 by decide)
        nlinarith [show 0 ≤ (m : ℝ)^4 by positivity]
  refine le_add_of_nonneg_of_le
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun k hk => pow_nonneg (hu k hk) _)) ?_
  have hq' := pow_le_pow_left₀ (sq_nonneg S) hsq q
  rw [mul_pow, ← pow_mul, ← pow_mul] at hq'
  exact hq'.trans (mul_le_mul_of_nonneg_left hprod (by positivity))

end
end FixedChart
