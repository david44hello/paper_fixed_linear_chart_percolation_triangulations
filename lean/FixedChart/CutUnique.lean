-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Cut

@[expose] public section

/-! # A directed edge belongs to at most one excursion of a fixed rim
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open SimpleGraph RingCount
open _root_.FixedChart.Count
variable {V : Type} {G : SimpleGraph V} {u v : V}

theorem reverse_step {L : List V} (h : UsesStep L u v) : UsesStep L.reverse v u := by
  obtain ⟨l,r,rfl⟩ := h
  exact ⟨r.reverse,l.reverse,by simp [List.append_assoc]⟩

theorem step_mem {L : List V} (h : UsesStep L u v) : u ∈ L ∧ v ∈ L := by
  obtain ⟨l,r,rfl⟩ := h
  simp

theorem incoming {a b : V} (w : G.Walk a b) (h : v ∈ w.support) (hne : v ≠ a) :
    ∃ u, UsesStep w.support u v := by
  obtain ⟨u,_,hs⟩ := exists_outgoing_step w.reverse (by simpa using h) hne
  exact ⟨u,by simpa using reverse_step hs⟩

theorem step_not_start {a b : V} {w : G.Walk a b}
    (hp : w.IsPath) (hs : UsesStep w.support u v) : v ≠ a := by
  obtain ⟨l,r,h⟩ := hs
  have hnd := hp.support_nodup
  have hhead : w.support.head? = some a := by cases w <;> rfl
  rw [h] at hnd hhead
  cases l with
  | nil =>
    simp at hhead
    subst u
    have h' := (List.nodup_cons.mp hnd).1
    exact fun he => h' (by simp [he])
  | cons x xs =>
    simp at hhead
    subst x
    have h' := (List.nodup_cons.mp hnd).1
    exact fun he => h' (by simp [he])

private theorem step_cons (x : V) {L : List V} (h : UsesStep L u v) :
    UsesStep (x :: L) u v := by
  obtain ⟨l,r,rfl⟩ := h
  exact ⟨x::l,r,rfl⟩

private theorem head_or_tail {x y : V} {L : List V}
    (h : UsesStep (x :: y :: L) u v) : (x = u ∧ y = v) ∨ UsesStep (y :: L) u v := by
  obtain ⟨l,r,h⟩ := h
  cases l with
  | nil => simp at h; exact Or.inl ⟨h.1,h.2.1⟩
  | cons z zs => exact Or.inr ⟨zs,r,(List.cons.inj h).2⟩

/-- A predicate invariant across every consecutive pair of steps is
constant along a walk, with no need to choose a starting index. -/
theorem along_steps (R : V → V → Prop) (L : List V)
    (h : ∀ x y z, UsesStep L x y → UsesStep L y z → (R x y ↔ R y z)) :
    ∀ a b c d, UsesStep L a b → UsesStep L c d → (R a b ↔ R c d) := by
  induction L with
  | nil =>
    rintro a b c d ⟨l,r,he⟩
    have := congrArg List.length he
    simp at this
  | cons x L ih =>
    cases L with
    | nil =>
      rintro a b c d ⟨l,r,he⟩
      have := congrArg List.length he
      simp at this
      omega
    | cons y L =>
      have ha (a b) (he : UsesStep (x :: y :: L) a b) : R x y ↔ R a b := by
        rcases head_or_tail he with ⟨rfl,rfl⟩ | ht
        · rfl
        cases L with
        | nil =>
          obtain ⟨l,r,he'⟩ := ht
          have := congrArg List.length he'
          simp at this
          omega
        | cons z L =>
          have hyz : UsesStep (y::z::L) y z := ⟨[],L,rfl⟩
          exact (h x y z ⟨[],z::L,rfl⟩ (step_cons x hyz)).trans
            (ih (fun i j k a b => h i j k (step_cons x a) (step_cons x b)) _ _ _ _ hyz ht)
      exact fun a b c d hab hcd => (ha a b hab).symm.trans (ha c d hcd)

variable {T : PeriodicTriangulation} {p : Patch T} {D : FixedChart.Disk p} {P : List T.V}

theorem onEdge_right (hn : P.Nodup) {x y z : T.V}
    (h : OnEdge (T := T) P x y) (h' : OnEdge (T := T) P x z) : y = z := by
  obtain ⟨i,hx,hy⟩ := h
  obtain ⟨j,hx',hz⟩ := h'
  have e : i = j := Fin.ext (hn.getElem_inj_iff.mp (hx.trans hx'.symm))
  subst j
  exact hy.symm.trans hz

theorem onEdge_left (hn : P.Nodup) {x y z : T.V}
    (h : OnEdge (T := T) P x y) (h' : OnEdge (T := T) P z y) : x = z := by
  obtain ⟨i,hx,hy⟩ := h
  obtain ⟨j,hz,hy'⟩ := h'
  have he := hn.getElem_inj_iff.mp (hy.trans hy'.symm)
  have e : i.val = j.val := by
    have red (k : Fin P.length) : (k.val + 1) % P.length =
        if k.val + 1 < P.length then k.val + 1 else 0 := by
      split
      · exact Nat.mod_eq_of_lt (by omega)
      · rw [show k.val + 1 = P.length by omega, Nat.mod_self]
    rw [red,red] at he
    split_ifs at he <;> omega
  subst x z
  exact congrArg (fun a : Fin P.length => P[a.val]) (Fin.ext e : i = j)

theorem cut_unique (hn : P.Nodup) (g g' : Excursion D P) {u v : T.V}
    (h : UsesStep g.w.support u v) (h' : UsesStep g'.w.support u v) :
    ∀ x y, UsesStep g.w.support x y → UsesStep g'.w.support x y := by
  have prop (x y z) (a : UsesStep g.w.support x y) (b : UsesStep g.w.support y z) :
      UsesStep g'.w.support x y ↔ UsesStep g'.w.support y z := by
    have hi := g.interior y (step_mem a).2 (step_not_start g.path a)
      (step_not_start g.path.reverse (by simpa using reverse_step b))
    constructor
    · intro e
      have hne : y ≠ g'.b :=
        fun hy => Set.disjoint_left.mp D.disjoint hi (hy.symm ▸ g'.finish)
      obtain ⟨z',_,hz'⟩ := exists_outgoing_step g'.w (step_mem e).2 hne
      have eq := onEdge_right hn (g.follows y z b) (g'.follows y z' hz')
      rwa [eq]
    · intro e
      have hne : y ≠ g'.a :=
        fun hy => Set.disjoint_left.mp D.disjoint hi (hy.symm ▸ g'.start)
      obtain ⟨x',hx'⟩ := incoming g'.w (step_mem e).1 hne
      have eq := onEdge_left hn (g.follows x y a) (g'.follows x' y hx')
      rwa [eq]
  exact fun x y hxy => (along_steps (UsesStep g'.w.support) _ prop _ _ _ _ h hxy).mp h'

end
end FixedChart
