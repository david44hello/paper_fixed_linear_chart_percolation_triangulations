-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.SplitPath
public import FixedChart.CutUnique

@[expose] public section

/-! # First and last contacts and the intervening directed path

Walk decompositions for the landing argument in Lemma 3.2.
Version 1.
-/

set_option autoImplicit false

open SimpleGraph

namespace FixedChart
noncomputable section

variable {V : Type*} {G : SimpleGraph V} {a b u v x y m : V}

/-! ## First and last contacts with a vertex set -/

/-- Factor a walk at its first visit to `S`. The initial factor can
be trivial, and simplicity is unnecessary for this factorization. -/
private theorem first_contact_factor {S : Set V} (P : G.Walk u v)
    (hhit : ∃ z ∈ P.support, z ∈ S) :
    ∃ x ∈ S, ∃ (A : G.Walk u x) (R : G.Walk x v),
      P = A.append R ∧
      ∀ z ∈ A.support, z ∈ S → z = x := by
  classical
  revert hhit
  induction P with
  | @nil u =>
    rintro ⟨z, hz, hzS⟩
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst z
    refine ⟨u, hzS, Walk.nil, Walk.nil, rfl, ?_⟩
    intro z hz _
    simpa only [Walk.support_nil, List.mem_singleton] using hz
  | @cons u w v e P ih =>
    intro hhit
    by_cases hu : u ∈ S
    · refine ⟨u, hu, Walk.nil, Walk.cons e P, rfl, ?_⟩
      intro z hz _
      simpa only [Walk.support_nil, List.mem_singleton] using hz
    · obtain ⟨z, hz, hzS⟩ := hhit
      rw [Walk.support_cons, List.mem_cons] at hz
      have hzt : z ∈ P.support :=
        hz.resolve_left (fun h => hu (h ▸ hzS))
      obtain ⟨x, hx, A, R, hP, hA⟩ := ih ⟨z, hzt, hzS⟩
      refine ⟨x, hx, Walk.cons e A, R, ?_, ?_⟩
      · exact congrArg (fun q : G.Walk w v => Walk.cons e q) hP
      · intro t ht htS
        rw [Walk.support_cons, List.mem_cons] at ht
        exact hA t (ht.resolve_left (fun h => hu (h ▸ htS))) htS

/-- Split a simple walk at its first and last contacts with `S`.
The end pieces point inward from the original endpoints. Each meets
`S` only at its final vertex. The two contacts may coincide. -/
theorem first_last_contact {S : Set V} {P : G.Walk u v}
    (hP : P.IsPath) (hhit : ∃ z ∈ P.support, z ∈ S) :
    ∃ x ∈ S, ∃ y ∈ S,
      ∃ (A : G.Walk u x) (M : G.Walk x y) (B : G.Walk v y),
        P = (A.append M).append B.reverse ∧
        A.IsPath ∧ M.IsPath ∧ B.IsPath ∧
        (∀ z ∈ A.support, z ∈ S → z = x) ∧
        (∀ z ∈ B.support, z ∈ S → z = y) ∧
        A.support ⊆ P.support ∧ B.support ⊆ P.support := by
  obtain ⟨x, hx, A, R, hAR, hA⟩ := first_contact_factor P hhit
  obtain ⟨y, hy, B, N, hBN, hB⟩ :=
    first_contact_factor (S := S) R.reverse
      ⟨x, Walk.end_mem_support R.reverse, hx⟩
  have hR : R = N.reverse.append B.reverse := by
    simpa only [Walk.reverse_reverse, Walk.reverse_append] using
      congrArg (fun q : G.Walk v x => q.reverse) hBN
  have he : P = (A.append N.reverse).append B.reverse := by
    rw [hAR, hR, Walk.append_assoc]
  rw [he] at hP
  obtain ⟨hAM, hBr, _⟩ :=
    (isPath_append_iff (A.append N.reverse) B.reverse).mp hP
  obtain ⟨hAp, hM, _⟩ := (isPath_append_iff A N.reverse).mp hAM
  refine ⟨x, hx, y, hy, A, N.reverse, B, he,
    hAp, hM, ?_, hA, hB, ?_, ?_⟩
  · simpa only [Walk.reverse_reverse] using hBr.reverse
  · intro z hz
    rw [hAR, Walk.mem_support_append_iff]
    exact Or.inl hz
  · intro z hz
    rw [he, Walk.mem_support_append_iff]
    right
    rw [Walk.support_reverse, List.mem_reverse]
    exact hz

/-! ## Comparing two prefixes of the same walk -/

/-- Equal vertex lists have equal initial vertices. -/
private theorem start_eq_of_support_eq {c : V}
    (p : G.Walk a b) (q : G.Walk c b)
    (h : p.support = q.support) : a = c := by
  have hp : p.support.head? = some a := by cases p <;> rfl
  have hq : q.support.head? = some c := by cases q <;> rfl
  rw [h, hq] at hp
  exact (Option.some.inj hp).symm

/-- Of two prefixes of the same vertex sequence, a prefix containing
`m` extends any prefix missing `m`. Peel off their common initial
edges until the shorter prefix is exhausted. -/
private theorem prefix_extension (A : G.Walk a x) (D : G.Walk y b)
    (m : V) :
    ∀ (R : G.Walk x b) (C : G.Walk a y),
      (A.append R).support = (C.append D).support →
      m ∉ A.support → m ∈ C.support →
      ∃ M : G.Walk x y, C = A.append M := by
  induction A with
  | nil =>
    intro R C _ _ _
    exact ⟨C, rfl⟩
  | @cons a c x e A ih =>
    intro R C he hA hC
    rw [Walk.support_cons, List.mem_cons, not_or] at hA
    cases C with
    | nil =>
      simp only [Walk.support_nil, List.mem_singleton] at hC
      exact (hA.1 hC).elim
    | cons f C =>
      rw [Walk.support_cons, List.mem_cons] at hC
      change a :: (A.append R).support =
        a :: (C.append D).support at he
      have ht := (List.cons.inj he).2
      have hc := start_eq_of_support_eq (A.append R) (C.append D) ht
      subst c
      obtain ⟨M, hM⟩ :=
        ih R C ht hA.2 (hC.resolve_left hA.1)
      subst C
      exact ⟨M, rfl⟩

/-- If the prefix through `x` and the suffix from `y` both miss a
visited vertex `m`, the marks occur in the required order. The
intervening simple walk inherits every directed step from `γ`. -/
theorem exists_middle_of_missed_vertex [DecidableEq V]
    {γ : G.Walk a b} (hγ : γ.IsPath)
    (hx : x ∈ γ.support) (hy : y ∈ γ.support)
    (hm : m ∈ γ.support)
    (hleft : m ∉ (γ.takeUntil x hx).support)
    (hright : m ∉ (γ.dropUntil y hy).support) :
    ∃ M : G.Walk x y,
      γ = ((γ.takeUntil x hx).append M).append (γ.dropUntil y hy) ∧
      M.IsPath ∧
      ∀ u v, Count.UsesStep M.support u v →
        Count.UsesStep γ.support u v := by
  have hm' : m ∈ (γ.takeUntil y hy).support :=
    ((mem_support_iff_takeUntil_or_dropUntil γ hy).mp hm).resolve_right hright
  have he :
      ((γ.takeUntil x hx).append (γ.dropUntil x hx)).support =
        ((γ.takeUntil y hy).append (γ.dropUntil y hy)).support := by
    rw [γ.take_spec hx, γ.take_spec hy]
  obtain ⟨M, hM⟩ :=
    prefix_extension (γ.takeUntil x hx) (γ.dropUntil y hy) m
      (γ.dropUntil x hx) (γ.takeUntil y hy) he hleft hm'
  have hp := (isPath_takeUntil_dropUntil hγ hy).1
  rw [hM] at hp
  have hpath := ((isPath_append_iff (γ.takeUntil x hx) M).mp hp).2.1
  refine ⟨M, ?_, hpath, ?_⟩
  · rw [← hM, γ.take_spec hy]
  · intro u v huv
    apply usesStep_of_takeUntil hy
    rw [hM, usesStep_append_iff]
    exact Or.inr huv

end
end FixedChart
