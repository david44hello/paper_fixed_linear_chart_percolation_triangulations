-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import FixedChart.Defs
public import FixedChart.Winding
public import FixedChart.SplitPath
public import FixedChart.Turning

@[expose] public section

/-! # Complementary simple arcs of a polygonal boundary

Version 1.
-/

set_option autoImplicit false

open PercolationRSW SimpleGraph

namespace FixedChart
noncomputable section

namespace Winding

open Chain _root_.FixedChart.Count

variable {V : Type}

/-- Appending a final edge adds its oriented contribution. -/
private theorem walk_snoc (f : V → V → ℤ) (L : List V) (x y : V) :
    walk f (L ++ [x, y]) = walk f (L ++ [x]) + edge f x y := by
  induction L with
  | nil => simp [walk]
  | cons z L ih =>
    cases L with
    | nil => simp [walk]
    | cons w L =>
      simp only [List.cons_append] at ih
      simp only [List.cons_append, walk, ih, add_assoc]

/-- Reversing a vertex list negates its current. -/
private theorem walk_reverse (f : V → V → ℤ) (L : List V) :
    walk f L.reverse = -walk f L := by
  induction L with
  | nil => simp [walk]
  | cons x L ih =>
    cases L with
    | nil => simp [walk]
    | cons y L =>
      rw [List.reverse_cons] at ih
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc]
      change walk f (L.reverse ++ [y, x]) = -walk f (x :: y :: L)
      rw [walk_snoc, ih, edge_flip f x y]
      simp only [walk]
      abel

private theorem walk_prepend {G : SimpleGraph V} {x y z : V}
    (f : V → V → ℤ) (e : G.Adj x y) (w : G.Walk y z) :
    walk f (Walk.cons e w).support = edge f x y + walk f w.support := by
  cases w <;> simp only [Walk.support_cons, Walk.support_nil, walk]

/-- Follow an enumeration for `n` steps from index `s`. Injectivity
on intervals shorter than `N` gives a simple path. The support,
directed steps and current all use the same offsets. -/
private theorem interval_walk {G : SimpleGraph V}
    (v : ℕ → V) (hadj : ∀ k : ℕ, G.Adj (v k) (v (k + 1)))
    {N : ℕ} (hinj : ∀ (s : ℕ) {i j : ℕ}, i < N → j < N →
      v (s + i) = v (s + j) → i = j)
    (s n : ℕ) (hn : n < N) {x y : V}
    (hx : v s = x) (hy : v (s + n) = y) :
    ∃ w : G.Walk x y, w.IsPath ∧
      (∀ z ∈ w.support, ∃ i ≤ n, z = v (s + i)) ∧
      (∀ i < n, UsesStep w.support (v (s + i)) (v (s + i + 1))) ∧
      (∀ f, walk f w.support = across f (fun i => v (s + i)) n) := by
  subst x y
  induction n generalizing s with
  | zero =>
    refine ⟨Walk.nil, .nil, ?_, ?_, ?_⟩
    · intro z hz
      refine ⟨0, le_rfl, ?_⟩
      simpa only [Walk.support_nil, List.mem_singleton, Nat.add_zero] using hz
    · intro i hi
      omega
    · intro f
      simp [Walk.support_nil, walk, across]
  | succ n ih =>
    have shift (i : ℕ) : s + i.succ = s + 1 + i := by omega
    rw [shift n]
    obtain ⟨w, hp, hm, hs, hf⟩ := ih (s + 1) (by omega)
    refine ⟨Walk.cons (hadj s) w, ?_, ?_, ?_, ?_⟩
    · rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
      refine ⟨?_, hp.support_nodup⟩
      intro h
      obtain ⟨i, hi, he⟩ := hm _ h
      rw [← shift i] at he
      have heq := hinj s (by omega : 0 < N)
        (by omega : i.succ < N) he
      omega
    · intro z hz
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with hz | hz
      · exact ⟨0, Nat.zero_le _, hz⟩
      · obtain ⟨i, hi, he⟩ := hm z hz
        refine ⟨i.succ, Nat.succ_le_succ hi, ?_⟩
        rw [shift i]
        exact he
    · intro i hi
      rw [usesStep_cons_iff]
      cases i with
      | zero => exact Or.inl ⟨rfl, rfl⟩
      | succ i =>
        rw [shift i]
        exact Or.inr (hs i (by omega))
    · intro f
      rw [walk_prepend f, hf f,
        across_split f (fun i => v (s + i)) (show 1 ≤ n.succ by omega)]
      simp [across, Nat.add_assoc]

/-- The positive boundary interval from `a` to `b` and the reverse
of its complement are simple paths meeting only at their endpoints.
Their difference traverses the entire oriented boundary once. -/
theorem arcs {T : PeriodicTriangulation} {p : Patch T} {B : Frontier p}
    {a b : T.V} (ha : a ∈ B.D.boundary) (hb : b ∈ B.D.boundary)
    (hne : a ≠ b) : Nonempty (Arcs B a b) := by
  obtain ⟨s, _, hs⟩ := Splitting.index_at (B := B) 0 ha
  rw [Nat.zero_add] at hs
  obtain ⟨n, hn, ht⟩ := Splitting.index_at (B := B) s hb
  have hnpos : 0 < n := Nat.pos_of_ne_zero (by
    rintro rfl
    exact hne (hs.symm.trans ht))
  have hturn : B.atIndex (s + B.cycle.length) = a := by
    refine Eq.trans ?_ hs
    apply B.simple.2.1.getElem_inj_iff.mpr
    exact Nat.add_mod_right _ _
  have hback : B.atIndex (s + n + (B.cycle.length - n)) = a := by
    rw [Nat.add_assoc, Nat.add_sub_of_le hn.le]
    exact hturn
  have build := interval_walk (G := T.G) (N := B.cycle.length)
    B.atIndex (cycleVertex_adj B.simple) (cycleVertex_inj B.simple)
  obtain ⟨q, hq, hqm, hstep, hmass⟩ := build s n hn hs ht
  obtain ⟨r, hr, hrm, _, hrest⟩ :=
    build (s + n) (B.cycle.length - n) (by omega) ht hback
  have hrev (z : T.V) (hz : z ∈ r.reverse.support) :
      ∃ j ≤ B.cycle.length - n, z = B.atIndex (s + (n + j)) := by
    rw [Walk.support_reverse, List.mem_reverse] at hz
    simpa only [Nat.add_assoc] using hrm z hz
  refine ⟨{
    start := s
    len := n
    short := hn
    first := hs
    last := ht
    left := q
    right := r.reverse
    lp := hq
    rp := hr.reverse
    lv := ?_
    rv := ?_
    meet := ?_
    step := hstep
    mass := hmass
    total := ?_
  }⟩
  · intro z hz
    obtain ⟨i, _, rfl⟩ := hqm z hz
    exact Splitting.on_boundary B (s + i)
  · intro z hz
    obtain ⟨j, _, rfl⟩ := hrev z hz
    exact Splitting.on_boundary B (s + (n + j))
  · intro z hz hz'
    obtain ⟨i, hi, hzi⟩ := hqm z hz
    obtain ⟨j, hj, hzj⟩ := hrev z hz'
    by_cases h : n + j = B.cycle.length
    · left
      rw [hzj, h]
      exact hturn
    · right
      have hij : i = n + j :=
        cycleVertex_inj B.simple s (hi.trans_lt hn)
          (by omega : n + j < B.cycle.length) (hzi.symm.trans hzj)
      rw [hzi, show i = n by omega]
      exact ht
  · intro f
    rw [hmass f, Walk.support_reverse, walk_reverse, hrest f, sub_neg_eq_add]
    simpa only [Nat.add_assoc] using
      (across_split f (fun i => B.atIndex (s + i)) hn.le).symm

end Winding
end
end FixedChart
