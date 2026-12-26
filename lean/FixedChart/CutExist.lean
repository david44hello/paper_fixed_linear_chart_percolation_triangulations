-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Cut

@[expose] public section

/-! # Existence of a directed cut excursion

Enumerate the cycle from an exterior vertex and retain the maximal
interior interval containing the specified edge, together with its
two neighboring boundary vertices.
-/

set_option autoImplicit false

open PercolationRSW SimpleGraph
open scoped Classical

namespace FixedChart
noncomputable section

/-- Prepending an edge adds exactly one directed step. -/
private theorem cut_step_cons {V : Type*} {G : SimpleGraph V}
    {a b c x y : V} (hab : G.Adj a b) (w : G.Walk b c) :
    Count.UsesStep (Walk.cons hab w).support x y ↔
      (a = x ∧ b = y) ∨ Count.UsesStep w.support x y := by
  rw [Walk.support_cons]
  constructor
  · rintro ⟨l, r, he⟩
    cases l with
    | nil =>
      change a :: w.support = x :: y :: r at he
      have hw : w.support = b :: w.support.tail := by
        cases w <;> rfl
      rw [hw] at he
      exact Or.inl ⟨(List.cons.inj he).1,
        (List.cons.inj (List.cons.inj he).2).1⟩
    | cons z l =>
      change a :: w.support = z :: (l ++ (x :: y :: r)) at he
      exact Or.inr ⟨l, r, (List.cons.inj he).2⟩
  · rintro (⟨rfl, rfl⟩ | ⟨l, r, he⟩)
    · refine ⟨[], w.support.tail, ?_⟩
      cases w <;> rfl
    · exact ⟨a :: l, r, congrArg (List.cons a) he⟩

/-- The walk along an injectively enumerated interval is a path.
Its directed steps are precisely the consecutive pairs in the interval. -/
private theorem cut_walk {V : Type*} {G : SimpleGraph V}
    (f : ℕ → V) (hadj : ∀ k : ℕ, G.Adj (f k) (f (k + 1)))
    {N : ℕ} (hinj : ∀ i j : ℕ, i < N → j < N → f i = f j → i = j)
    (a n : ℕ) (hend : a + n < N) :
    ∃ w : G.Walk (f a) (f (a + n)), w.IsPath ∧
      (∀ z ∈ w.support, ∃ k : ℕ, a ≤ k ∧ k ≤ a + n ∧ f k = z) ∧
      (∀ x y, Count.UsesStep w.support x y ↔
        ∃ k : ℕ, a ≤ k ∧ k < a + n ∧ f k = x ∧ f (k + 1) = y) := by
  induction n generalizing a with
  | zero =>
    refine ⟨Walk.nil, .nil, ?_, ?_⟩
    · intro z hz
      have he : z = f a := by
        simpa only [Walk.support_nil, List.mem_singleton] using hz
      exact ⟨a, le_rfl, le_rfl, he.symm⟩
    · intro x y
      constructor
      · rintro ⟨l, r, he⟩
        have hlen := congrArg List.length he
        simp only [Walk.support_nil, List.length_append, List.length_cons,
          List.length_nil] at hlen
        omega
      · rintro ⟨k, hk, hk', _⟩
        omega
  | succ n ih =>
    have he : a + n.succ = a + 1 + n := by omega
    rw [he]
    obtain ⟨w, hp, hm, hs⟩ := ih (a + 1) (by omega)
    refine ⟨Walk.cons (hadj a) w, ?_, ?_, ?_⟩
    · have hnot : f a ∉ w.support := by
        intro h
        obtain ⟨k, hk, hk', heq⟩ := hm _ h
        have hka := hinj k a (by omega) (by omega) heq
        omega
      rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      exact ⟨hnot, hp.support_nodup⟩
    · intro z hz
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with hz | hz
      · exact ⟨a, le_rfl, by omega, hz.symm⟩
      · obtain ⟨k, hk, hk', heq⟩ := hm z hz
        exact ⟨k, by omega, hk', heq⟩
    · intro x y
      rw [cut_step_cons, hs x y]
      constructor
      · rintro (⟨hx, hy⟩ | ⟨k, hk, hk', hx, hy⟩)
        · exact ⟨a, le_rfl, by omega, hx, hy⟩
        · exact ⟨k, by omega, hk', hx, hy⟩
      · rintro ⟨k, hk, hk', hx, hy⟩
        by_cases hka : k = a
        · subst k
          exact Or.inl ⟨hx, hy⟩
        · exact Or.inr ⟨k, by omega, hk', hx, hy⟩

/-- The last non-interior visit before the given step and the first
one after it are boundary visits. Neither can be the exterior vertex
at which the enumeration starts and ends. -/
private theorem cut_interval {T : PeriodicTriangulation} {p : Patch T}
    (D : Disk p) (f : ℕ → T.V)
    (hadj : ∀ k : ℕ, T.G.Adj (f k) (f (k + 1)))
    {N i : ℕ} (hi : i < N)
    (h0 : f 0 ∉ D.inside ∪ D.boundary)
    (hN : f N ∉ D.inside ∪ D.boundary)
    (hu : f i ∈ D.inside) (hv : f (i + 1) ∈ D.inside) :
    ∃ a b : ℕ, a < i ∧ i + 1 < b ∧ b < N ∧
      f a ∈ D.boundary ∧ f b ∈ D.boundary ∧
      ∀ k : ℕ, a < k → k < b → f k ∈ D.inside := by
  let A := (Finset.range (i + 1)).filter fun k => f k ∉ D.inside
  let B := (Finset.range (N + 1)).filter fun k =>
    i < k ∧ f k ∉ D.inside
  have hA : A.Nonempty := by
    refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    exact fun h => h0 (Or.inl h)
  have hB : B.Nonempty := by
    refine ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi, ?_⟩⟩
    exact fun h => hN (Or.inl h)
  let a := A.max' hA
  let b := B.min' hB
  have ha : a ∈ A := Finset.max'_mem A hA
  have hb : b ∈ B := Finset.min'_mem B hB
  simp only [A, Finset.mem_filter, Finset.mem_range] at ha
  simp only [B, Finset.mem_filter, Finset.mem_range] at hb
  have hai : a < i := by
    refine lt_of_le_of_ne (Nat.le_of_lt_succ ha.1) ?_
    intro e
    apply ha.2
    rw [e]
    exact hu
  have hib : i + 1 < b := by
    refine lt_of_le_of_ne (Nat.succ_le_of_lt hb.2.1) ?_
    intro e
    apply hb.2.2
    rw [← e]
    exact hv
  have hinside (k : ℕ) (hak : a < k) (hkb : k < b) :
      f k ∈ D.inside := by
    by_contra hn
    rcases le_or_gt k i with hki | hki
    · have hm : k ∈ A :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hki), hn⟩
      exact (not_le_of_gt hak) (Finset.le_max' A k hm)
    · have hm : k ∈ B :=
        Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (hkb.trans hb.1), hki, hn⟩
      exact (not_le_of_gt hkb) (Finset.min'_le B k hm)
  have haB : f a ∈ D.boundary := by
    have hnext := hinside (a + 1) (by omega) (by omega)
    exact Or.resolve_left (D.separates _ hnext _ (hadj a).symm) ha.2
  have hbB : f b ∈ D.boundary := by
    have hprev := hinside (b - 1) (by omega) (by omega)
    have he := hadj (b - 1)
    rw [show b - 1 + 1 = b by omega] at he
    exact Or.resolve_left (D.separates _ hprev _ he) hb.2.2
  have hbN : b < N := by
    refine lt_of_le_of_ne (Nat.le_of_lt_succ hb.1) ?_
    intro e
    apply hN
    rw [← e]
    exact Or.inr hbB
  exact ⟨a, b, hai, hib, hbN, haB, hbB, hinside⟩

/-- Complementary cyclic shifts cancel on the first period. -/
private theorem cut_shift {N x y i : ℕ} (hxy : x + y = N) (hi : i < N) :
    (x + (y + i) % N) % N = i := by
  rw [Nat.add_mod_mod, ← Nat.add_assoc, hxy, Nat.add_mod_left,
    Nat.mod_eq_of_lt hi]

/-- Every directed edge strictly inside the disk belongs to a directed
boundary-to-boundary excursion of a simple cycle that exits the disk. -/
theorem cut_exists {T : PeriodicTriangulation} {p : Patch T}
    (D : FixedChart.Disk p) {P : List T.V} (hP : T.IsSimplePrimalCycle P)
    (hout : Exits p P) {u v : T.V} (hu : u ∈ D.inside) (hv : v ∈ D.inside)
    (h : RingCount.OnEdge (T := T) P u v) :
    ∃ g : Excursion D P, Count.UsesStep g.w.support u v := by
  obtain ⟨z, hz, hfar⟩ := hout
  obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hz
  have hlen : 0 < P.length := (Nat.zero_le s).trans_lt hs
  let f (k : ℕ) : T.V :=
    P[(s + k) % P.length]'(Nat.mod_lt _ hlen)
  -- The two ends of the unrolled cycle are strictly exterior.
  have h0 : f 0 ∉ D.inside ∪ D.boundary := by
    have he : f 0 = P[s] :=
      hP.2.1.getElem_inj_iff.mpr (Nat.mod_eq_of_lt hs)
    rw [he]
    exact D.exit hfar
  have hN : f P.length ∉ D.inside ∪ D.boundary := by
    have he : f P.length = f 0 := by
      apply hP.2.1.getElem_inj_iff.mpr
      change (s + P.length) % P.length = s % P.length
      rw [Nat.add_mod_right]
    rw [he]
    exact h0
  -- Every consecutive pair follows the original cyclic orientation.
  have hnext (k : ℕ) :
      ((s + k) % P.length + 1) % P.length =
        (s + (k + 1)) % P.length := by
    rw [Nat.mod_add_mod, Nat.add_assoc]
  have hedge (k : ℕ) :
      RingCount.OnEdge (T := T) P (f k) (f (k + 1)) := by
    refine ⟨⟨(s + k) % P.length, Nat.mod_lt _ hlen⟩, rfl, ?_⟩
    exact hP.2.1.getElem_inj_iff.mpr (hnext k)
  have hadj (k : ℕ) : T.G.Adj (f k) (f (k + 1)) := by
    obtain ⟨j, hj, hj'⟩ := hedge k
    rw [← hj, ← hj']
    exact hP.2.2 j
  -- The rotated enumeration is injective before the repeated exit.
  have hinj (j k : ℕ) (hj : j < P.length) (hk : k < P.length)
      (he : f j = f k) : j = k := by
    have hm : (s + j) % P.length = (s + k) % P.length :=
      hP.2.1.getElem_inj_iff.mp he
    have hsum : P.length - s + s = P.length := by omega
    calc
      j = (P.length - s + (s + j) % P.length) % P.length :=
        (cut_shift hsum hj).symm
      _ = (P.length - s + (s + k) % P.length) % P.length := by rw [hm]
      _ = k := cut_shift hsum hk
  -- Locate the specified directed edge in this enumeration.
  obtain ⟨j, hu', hv'⟩ := h
  let i := (P.length - s + j.val) % P.length
  have hi : i < P.length := Nat.mod_lt _ hlen
  have hij : (s + i) % P.length = j.val :=
    cut_shift (show s + (P.length - s) = P.length by omega) j.isLt
  have hfu : f i = u := by
    rw [← hu']
    exact hP.2.1.getElem_inj_iff.mpr hij
  have hfv : f (i + 1) = v := by
    rw [← hv']
    apply hP.2.1.getElem_inj_iff.mpr
    change (s + (i + 1)) % P.length = (j.val + 1) % P.length
    rw [← hnext i, hij]
  have hui : f i ∈ D.inside := by
    rw [hfu]
    exact hu
  have hvi : f (i + 1) ∈ D.inside := by
    rw [hfv]
    exact hv
  obtain ⟨a, b, hai, hib, hbN, ha, hb, hinside⟩ :=
    cut_interval D f hadj hi h0 hN hui hvi
  -- Realize the entire closed interval as a simple directed walk.
  have hex := cut_walk f hadj hinj a (b - a) (by omega)
  rw [show a + (b - a) = b by omega] at hex
  obtain ⟨w, hp, hsupp, hsteps⟩ := hex
  refine ⟨⟨f a, f b, w, hp, ha, hb, ?_, ?_, ?_⟩, ?_⟩
  · intro he
    have hab := hinj a b (by omega) hbN he
    omega
  · intro x hx hxa hxb
    obtain ⟨k, hak, hkb, rfl⟩ := hsupp x hx
    exact hinside k
      (lt_of_le_of_ne hak fun e => hxa (congrArg f e.symm))
      (lt_of_le_of_ne hkb fun e => hxb (congrArg f e))
  · intro x y hxy
    obtain ⟨k, _, _, rfl, rfl⟩ := (hsteps x y).mp hxy
    exact hedge k
  · exact (hsteps u v).mpr ⟨i, hai.le, by omega, hfu, hfv⟩

end
end FixedChart
