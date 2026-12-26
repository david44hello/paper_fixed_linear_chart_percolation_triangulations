-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Cut
public import PercolationRSW.PlanarGeometry

@[expose] public section

/-! # Deterministic cyclic cuts and end intervals
Section 3, version 1. -/

set_option autoImplicit false

open PercolationRSW
open scoped Classical Fin.CommRing

namespace FixedChart
noncomputable section

/-! ## Arithmetic of cyclic indices -/

private theorem cyclic_cast_add {n : ℕ} [NeZero n] (a b : ℕ) :
    (a : Fin n) + (b : Fin n) = ((a + b : ℕ) : Fin n) := by
  apply Fin.ext
  change (a % n + b % n) % n = (a + b) % n
  exact (Nat.add_mod a b n).symm

private theorem cyclic_cast_sub {n : ℕ} [NeZero n] (a b : ℕ) :
    ((a + b : ℕ) : Fin n) - (b : Fin n) = (a : Fin n) := by
  rw [← cyclic_cast_add]
  let x : Fin n := a
  let y : Fin n := b
  have hy := y.isLt
  have he : n - y.val + (x.val + y.val) = n + x.val := by omega
  apply Fin.ext
  change (n - y.val + (x.val + y.val) % n) % n = x.val
  rw [Nat.add_mod_mod, he, Nat.add_mod_left, Nat.mod_eq_of_lt x.isLt]

/-- Mark the multiples of `m` up to `n`. The initial multiple is zero,
and a final multiple equal to `n` repeats that same cyclic index. -/
def cyclicCuts (n : ℕ) [NeZero n] (m : ℕ) : Finset (Fin n) :=
  (Finset.range (n / m + 1)).image
    (fun q : ℕ => ((m * q : ℕ) : Fin n))

theorem cyclicCuts_card (n : ℕ) [NeZero n] (m : ℕ) :
    (cyclicCuts n m).card ≤ n / m + 1 := by
  unfold cyclicCuts
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_range]

/-- Every index reaches a cut in either direction within `m` steps.
The last incomplete block ends at the cut at zero. -/
theorem cyclicCuts_steps {n : ℕ} [NeZero n] {m : ℕ}
    (hm : 0 < m) (j : Fin n) :
    (∃ k : ℕ, k ≤ m ∧ j + (k : Fin n) ∈ cyclicCuts n m) ∧
    (∃ k : ℕ, k ≤ m ∧ j - (k : Fin n) ∈ cyclicCuts n m) := by
  have put (q : ℕ) (hq : m * q ≤ n) :
      ((m * q : ℕ) : Fin n) ∈ cyclicCuts n m := by
    have hdiv : q ≤ n / m := by
      apply (Nat.le_div_iff_mul_le hm).mpr
      rw [Nat.mul_comm]
      exact hq
    exact Finset.mem_image.mpr
      ⟨q, Finset.mem_range.mpr (Nat.lt_succ_of_le hdiv), rfl⟩
  let x := j.val
  let q := x / m
  let b := x % m
  have hx : x < n := j.isLt
  have hj : (x : Fin n) = j := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt hx
  have hb : b < m := Nat.mod_lt x hm
  have he : m * q + b = x := Nat.div_add_mod x m
  rw [← hj]
  constructor
  · obtain ⟨t, hxt, htx, ht⟩ :
        ∃ t : ℕ, x < t ∧ t ≤ x + m ∧ (t : Fin n) ∈ cyclicCuts n m := by
      have hstep : m * (q + 1) = m * q + m := Nat.mul_succ m q
      by_cases h : m * (q + 1) ≤ n
      · exact ⟨m * (q + 1), by omega, by omega, put _ h⟩
      · have hz : (n : Fin n) = ((m * 0 : ℕ) : Fin n) := by
          apply Fin.ext
          change n % n = (m * 0) % n
          rw [Nat.mod_self, Nat.mul_zero, Nat.zero_mod]
        refine ⟨n, hx, by omega, ?_⟩
        rw [hz]
        exact put 0 (by simp)
    refine ⟨t - x, by omega, ?_⟩
    rw [cyclic_cast_add, show x + (t - x) = t by omega]
    exact ht
  · refine ⟨b, hb.le, ?_⟩
    rw [← he, cyclic_cast_sub]
    exact put q (by omega)

/-- A uniform deterministic bound for the number of cyclic cuts.
The block size is `⌊δ * R / d⌋₊`. -/
theorem cyclic_marks (C d δ : ℝ) (hC : 0 < C) (hd : 0 < d) (hδ : 0 < δ) :
    ∃ M : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ R : ℝ, r < R →
      ∀ (n : ℕ) [NeZero n], 0 < n → (n : ℝ) ≤ C * R →
        ∃ S : Finset (Fin n), S.card ≤ M ∧ ∀ j : Fin n,
          (∃ k : ℕ, (k : ℝ) * d ≤ δ * R ∧ j + (k : Fin n) ∈ S) ∧
          (∃ k : ℕ, (k : ℝ) * d ≤ δ * R ∧ j - (k : Fin n) ∈ S) := by
  refine ⟨⌊2 * C * d / δ⌋₊ + 1, 2 * d / δ, by positivity, ?_⟩
  intro R hR n _inst _hn hlen
  let m := ⌊δ * R / d⌋₊
  have hRp : 0 < R := lt_trans (by positivity) hR
  have hlarge : 2 * d < δ * R := by
    rw [mul_comm δ R]
    exact (div_lt_iff₀ hδ).mp hR
  have hm : 0 < m := by
    change 1 ≤ ⌊δ * R / d⌋₊
    apply Nat.le_floor
    rw [Nat.cast_one, le_div_iff₀ hd, one_mul]
    linarith only [hlarge, hd]
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hfloor : (m : ℝ) * d ≤ δ * R := by
    apply (le_div_iff₀ hd).mp
    exact Nat.floor_le (by positivity)
  have hround : δ * R / d < (m : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hhalf : δ * R ≤ 2 * (m : ℝ) * d := by
    linarith only [hlarge, (div_lt_iff₀ hd).mp hround]
  have hcount : n / m ≤ ⌊2 * C * d / δ⌋₊ := by
    let q := n / m
    have hq : m * q ≤ n := by
      have he : m * q + n % m = n := Nat.div_add_mod n m
      omega
    have hq' : (m : ℝ) * (q : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hq
    apply Nat.le_floor
    apply (le_div_iff₀ hδ).mpr
    apply le_of_mul_le_mul_right _ hm'
    calc
      (q : ℝ) * δ * (m : ℝ) = (m : ℝ) * (q : ℝ) * δ := by ring
      _ ≤ C * R * δ :=
        mul_le_mul_of_nonneg_right (hq'.trans hlen) hδ.le
      _ = C * (δ * R) := by ring
      _ ≤ C * (2 * (m : ℝ) * d) :=
        mul_le_mul_of_nonneg_left hhalf hC.le
      _ = 2 * C * d * (m : ℝ) := by ring
  have hcost (k : ℕ) (hk : k ≤ m) : (k : ℝ) * d ≤ δ * R :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hd.le).trans hfloor
  refine ⟨cyclicCuts n m,
    (cyclicCuts_card n m).trans (Nat.succ_le_succ hcount), ?_⟩
  intro j
  obtain ⟨⟨a, ha, hma⟩, ⟨b, hb, hmb⟩⟩ := cyclicCuts_steps hm j
  exact ⟨⟨a, hcost a ha, hma⟩, ⟨b, hcost b hb, hmb⟩⟩

/-! ## First and last cuts on an unrolled interval -/

/-- The extremal occurrences of a predicate on a closed interval of
natural offsets, including either endpoint when it satisfies the predicate. -/
theorem first_last_on_interval (p : ℕ → Prop) (ℓ : ℕ)
    (hne : ∃ i : ℕ, i ≤ ℓ ∧ p i) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ ℓ ∧ p a ∧ p b ∧
      ∀ i : ℕ, i ≤ ℓ → p i → a ≤ i ∧ i ≤ b := by
  let A := (Finset.range (ℓ + 1)).filter p
  have mem (i : ℕ) : i ∈ A ↔ i ≤ ℓ ∧ p i := by
    simp only [A, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  obtain ⟨i, hi, hpi⟩ := hne
  have hA : A.Nonempty := ⟨i, (mem i).mpr ⟨hi, hpi⟩⟩
  let a := A.min' hA
  let b := A.max' hA
  have ha : a ∈ A := Finset.min'_mem A hA
  have hb : b ∈ A := Finset.max'_mem A hA
  refine ⟨a, b, Finset.le_max' A a ha, ((mem b).mp hb).1,
    ((mem a).mp ha).2, ((mem b).mp hb).2, ?_⟩
  intro j hj hpj
  have hjA := (mem j).mpr ⟨hj, hpj⟩
  exact ⟨Finset.min'_le A j hjA, Finset.le_max' A j hjA⟩

/-- On an interval longer than twice the marking budget, the first and
last marked offsets are strictly ordered. Both end intervals have cost
at most `L`, even when the interval crosses the cyclic origin. -/
theorem cyclic_first_last {n : ℕ} [NeZero n] {S : Finset (Fin n)}
    {d L : ℝ} (hd : 0 < d)
    (hS : ∀ j : Fin n,
      (∃ k : ℕ, (k : ℝ) * d ≤ L ∧ j + (k : Fin n) ∈ S) ∧
      (∃ k : ℕ, (k : ℝ) * d ≤ L ∧ j - (k : Fin n) ∈ S))
    (s ℓ : ℕ) (hlong : 2 * L < (ℓ : ℝ) * d) :
    ∃ a b : ℕ, a < b ∧ b ≤ ℓ ∧
      ((s + a : ℕ) : Fin n) ∈ S ∧ ((s + b : ℕ) : Fin n) ∈ S ∧
      (a : ℝ) * d ≤ L ∧ ((ℓ - b : ℕ) : ℝ) * d ≤ L ∧
      ∀ i : ℕ, i ≤ ℓ → ((s + i : ℕ) : Fin n) ∈ S → a ≤ i ∧ i ≤ b := by
  obtain ⟨u, hu, hSu⟩ := (hS (s : Fin n)).1
  obtain ⟨v, hv, hSv⟩ := (hS ((s + ℓ : ℕ) : Fin n)).2
  have huv : u + v < ℓ := by
    by_contra! hle
    have hmul : (ℓ : ℝ) * d ≤ ((u + v : ℕ) : ℝ) * d :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hd.le
    rw [Nat.cast_add, add_mul] at hmul
    linarith only [hu, hv, hlong, hmul]
  rw [cyclic_cast_add] at hSu
  have he : s + ℓ = s + (ℓ - v) + v := by omega
  rw [he, cyclic_cast_sub] at hSv
  obtain ⟨a, b, _, hb, haS, hbS, hext⟩ :=
    first_last_on_interval
      (fun i => ((s + i : ℕ) : Fin n) ∈ S) ℓ
      ⟨u, by omega, hSu⟩
  have hau : a ≤ u := (hext u (by omega) hSu).1
  have hvb : ℓ - v ≤ b := (hext (ℓ - v) (by omega) hSv).2
  have hright : ℓ - b ≤ v := by omega
  refine ⟨a, b, by omega, hb, haS, hbS, ?_, ?_, hext⟩
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hau) hd.le).trans hu
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hright) hd.le).trans hv

/-! ## Periodic enumeration of a simple primal cycle -/

variable {T : PeriodicTriangulation} {P : List T.V}

/-- Consecutive terms follow a directed edge of the original list,
including the edge from the last vertex to the first. -/
theorem cycleVertex_onEdge (hP : T.IsSimplePrimalCycle P) (i : ℕ) :
    RingCount.OnEdge (T := T) P (cycleVertex hP i) (cycleVertex hP (i + 1)) := by
  have hp : 0 < P.length := lt_of_lt_of_le (by decide : 0 < 3) hP.1
  refine ⟨⟨i % P.length, Nat.mod_lt _ hp⟩, rfl, ?_⟩
  apply hP.2.1.getElem_inj_iff.mpr
  change (i % P.length + 1) % P.length = (i + 1) % P.length
  rw [Nat.mod_add_mod]

theorem cycleVertex_adj (hP : T.IsSimplePrimalCycle P) (i : ℕ) :
    T.G.Adj (cycleVertex hP i) (cycleVertex hP (i + 1)) := by
  obtain ⟨j, hj, hj'⟩ := cycleVertex_onEdge hP i
  rw [← hj, ← hj']
  exact hP.2.2 j

/-- The enumeration is injective on every interval of offsets shorter
than one complete turn. -/
theorem cycleVertex_inj (hP : T.IsSimplePrimalCycle P)
    (s : ℕ) {a b : ℕ} (ha : a < P.length) (hb : b < P.length)
    (he : cycleVertex hP (s + a) = cycleVertex hP (s + b)) :
    a = b := by
  have hp : 0 < P.length := lt_of_lt_of_le (by decide : 0 < 3) hP.1
  have hm : (s + a) % P.length = (s + b) % P.length :=
    hP.2.1.getElem_inj_iff.mp he
  have hs := Nat.mod_lt s hp
  have cancel (i : ℕ) (hi : i < P.length) :
      (P.length - s % P.length + (s + i) % P.length) % P.length = i := by
    have hshift : (s + i) % P.length =
        (s % P.length + i) % P.length := by
      rw [Nat.mod_add_mod]
    rw [hshift, Nat.add_mod_mod, ← Nat.add_assoc,
      Nat.sub_add_cancel hs.le, Nat.add_mod_left, Nat.mod_eq_of_lt hi]
  calc
    a = (P.length - s % P.length + (s + a) % P.length) % P.length :=
      (cancel a ha).symm
    _ = (P.length - s % P.length + (s + b) % P.length) % P.length := by
      rw [hm]
    _ = b := cancel b hb

/-- Every vertex at most `k` steps from the start of an arbitrary
periodic segment is within Euclidean distance `k * d` of that start. -/
theorem cycle_segment_dist (hP : T.IsSimplePrimalCycle P)
    {d : ℝ} (hd : T.dMax ≤ d) (s : ℕ) {i k : ℕ} (hi : i ≤ k) :
    ‖T.pos (cycleVertex hP (s + i)) - T.pos (cycleVertex hP s)‖ ≤
      (k : ℝ) * d := by
  have hdist (t : ℕ) :
      ‖T.pos (cycleVertex hP (s + t)) - T.pos (cycleVertex hP s)‖ ≤
        (t : ℝ) * d := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hadj := cycleVertex_adj hP (s + t)
      have hedge :=
        (T.edge_dist_le_dMax hadj.symm).trans hd
      have htri := dist_triangle
        (T.pos (cycleVertex hP (s + t + 1)))
        (T.pos (cycleVertex hP (s + t)))
        (T.pos (cycleVertex hP s))
      simp only [dist_eq_norm] at htri
      rw [Nat.cast_succ, add_mul, one_mul, add_comm ((t : ℝ) * d) d]
      exact htri.trans (add_le_add hedge ih)
  exact (hdist i).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (T.dMax_pos.le.trans hd))

/-- The same distance bound measured backwards from the final vertex
of a periodic segment. -/
theorem cycle_segment_dist_right (hP : T.IsSimplePrimalCycle P)
    {d : ℝ} (hd : T.dMax ≤ d) (s : ℕ) {i ℓ k : ℕ}
    (hi : i ≤ ℓ) (hk : ℓ - i ≤ k) :
    ‖T.pos (cycleVertex hP (s + i)) - T.pos (cycleVertex hP (s + ℓ))‖ ≤
      (k : ℝ) * d := by
  have h := cycle_segment_dist hP hd (s + i) hk
  rw [show s + i + (ℓ - i) = s + ℓ by omega, norm_sub_rev] at h
  exact h

/-! ## The bounded set of actual cut vertices -/

/-- Deterministic cyclic partition on the primal vertex list.
Every sufficiently long proper boundary interval has distinct first
and last cuts. All vertices of its two closed end intervals lie within
`δ * R` of the corresponding endpoint. -/
theorem cycle_partition (T : PeriodicTriangulation) (C d δ : ℝ)
    (hC : 0 < C) (hd : T.dMax ≤ d) (hδ : 0 < δ) :
    ∃ M : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ R : ℝ, r < R →
      ∀ (P : List T.V) (hP : T.IsSimplePrimalCycle P),
        (P.length : ℝ) ≤ C * R →
        ∃ B : Finset T.V, B.card ≤ M ∧ (∀ v ∈ B, v ∈ P) ∧
          (∀ s : ℕ,
            (∃ k : ℕ, k < P.length ∧ (k : ℝ) * d ≤ δ * R ∧
              cycleVertex hP (s + k) ∈ B) ∧
            (∃ k : ℕ, k < P.length ∧ (k : ℝ) * d ≤ δ * R ∧
              cycleVertex hP (s + P.length - k) ∈ B)) ∧
          ∀ s ℓ : ℕ, ℓ < P.length → 2 * (δ * R) < (ℓ : ℝ) * d →
            ∃ a b : ℕ, a < b ∧ b ≤ ℓ ∧
              cycleVertex hP (s + a) ∈ B ∧
              cycleVertex hP (s + b) ∈ B ∧
              cycleVertex hP (s + a) ≠ cycleVertex hP (s + b) ∧
              (a : ℝ) * d ≤ δ * R ∧
              ((ℓ - b : ℕ) : ℝ) * d ≤ δ * R ∧
              (∀ i : ℕ, i ≤ ℓ → cycleVertex hP (s + i) ∈ B →
                a ≤ i ∧ i ≤ b) ∧
              (∀ i : ℕ, i ≤ a →
                ‖T.pos (cycleVertex hP (s + i)) -
                  T.pos (cycleVertex hP s)‖ ≤ δ * R) ∧
              (∀ i : ℕ, b ≤ i → i ≤ ℓ →
                ‖T.pos (cycleVertex hP (s + i)) -
                  T.pos (cycleVertex hP (s + ℓ))‖ ≤ δ * R) := by
  have hd' : 0 < d := T.dMax_pos.trans_le hd
  obtain ⟨M, r, hr, hmarks⟩ := cyclic_marks C d δ hC hd' hδ
  refine ⟨M, r, hr, ?_⟩
  intro R hR P hP hlen
  have hp : 0 < P.length := lt_of_lt_of_le (by decide : 0 < 3) hP.1
  letI : NeZero P.length := ⟨hp.ne'⟩
  obtain ⟨S, hcard, hS⟩ := hmarks R hR P.length hp hlen
  let B := S.image (fun j : Fin P.length => P[j.val])
  have mem (i : ℕ) :
      cycleVertex hP i ∈ B ↔ (i : Fin P.length) ∈ S := by
    constructor
    · intro hi
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
      have he' : j = (i : Fin P.length) := by
        apply Fin.ext
        change j.val = i % P.length
        exact hP.2.1.getElem_inj_iff.mp he
      rw [← he']
      exact hj
    · intro hi
      exact Finset.mem_image.mpr ⟨(i : Fin P.length), hi, rfl⟩
  have reduce (k : ℕ) (hk : (k : ℝ) * d ≤ δ * R) :
      ∃ t : ℕ, t < P.length ∧ (t : ℝ) * d ≤ δ * R ∧
        (k : Fin P.length) = (t : Fin P.length) := by
    have ht := Nat.mod_lt k hp
    refine ⟨k % P.length, ht, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.mod_le k P.length)) hd'.le).trans hk
    · apply Fin.ext
      exact (Nat.mod_eq_of_lt ht).symm
  refine ⟨B, Finset.card_image_le.trans hcard, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact List.getElem_mem j.isLt
  · intro s
    obtain ⟨⟨u, hu, hSu⟩, ⟨v, hv, hSv⟩⟩ :=
      hS (s : Fin P.length)
    obtain ⟨a, ha, hda, ea⟩ := reduce u hu
    obtain ⟨b, hb, hdb, eb⟩ := reduce v hv
    rw [ea, cyclic_cast_add] at hSu
    have es : (s : Fin P.length) =
        ((s + P.length - b + b : ℕ) : Fin P.length) := by
      rw [show s + P.length - b + b = s + P.length by omega]
      apply Fin.ext
      change s % P.length = (s + P.length) % P.length
      rw [Nat.add_mod_right]
    rw [es, eb, cyclic_cast_sub] at hSv
    exact ⟨⟨a, ha, hda, (mem _).mpr hSu⟩,
      ⟨b, hb, hdb, (mem _).mpr hSv⟩⟩
  · intro s ℓ hℓ hlong
    obtain ⟨a, b, hab, hb, haS, hbS, hda, hdb, hext⟩ :=
      cyclic_first_last hd' hS s ℓ hlong
    refine ⟨a, b, hab, hb, (mem _).mpr haS, (mem _).mpr hbS,
      ?_, hda, hdb, ?_, ?_, ?_⟩
    · intro he
      exact hab.ne (cycleVertex_inj hP s (by omega) (by omega) he)
    · intro i hi hiB
      exact hext i hi ((mem _).mp hiB)
    · intro i hi
      exact (cycle_segment_dist hP hd s hi).trans hda
    · intro i hbi hi
      have hk : ℓ - i ≤ ℓ - b := by omega
      exact (cycle_segment_dist_right hP hd s hi hk).trans hdb

end
end FixedChart
