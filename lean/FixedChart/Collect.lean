-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Trace
public import FixedChart.Arm
public import FixedChart.CutExist

@[expose] public section

/-!
# Collecting the cut excursions of a finite family of rims

Choose one rim for each leaving label. Collect the excursions containing
supported directed edges and identify repeated choices by their label
and their full set of directed steps. The resulting family gives the
simultaneous recovery required by the two-fans statement.

Version 1.
Uses the supplied interface of `FixedChart.cut_exists`.
-/

set_option autoImplicit false

open BulkTransport PercolationRSW
open scoped Classical

namespace FixedChart
noncomputable section

open _root_.FixedChart.Count

section

variable {T : PeriodicTriangulation} {p : Patch T}
  {D : FixedChart.Disk p} {η ω : T.V → Bool}

/-! ## Supported edges give deep excursions -/

private theorem supported_vertex (D : FixedChart.Disk p)
    (t : ↥p.w.support) (j : Fin 3) :
    ‖T.pos (T.triVerts t.val j) - p.x‖ ≤ p.R / 3 ∧
      T.triVerts t.val j ∈ D.inside := by
  have htri : ‖T.pos (T.triVerts t.val j) - p.x‖ ≤
      ‖T.pos (T.triVerts t.val j) - T.barycenter t.val‖ +
        ‖T.barycenter t.val - p.x‖ := by
    simpa only [dist_eq_norm] using
      dist_triangle (T.pos (T.triVerts t.val j)) (T.barycenter t.val) p.x
  have hnear : ‖T.pos (T.triVerts t.val j) - p.x‖ ≤ p.R / 3 := by
    linarith only [htri, arm_vertex_barycenter_le T t.val j,
      p.inside t.val t.property, p.edges, p.size, RingCount.radius_pos p]
  refine ⟨hnear, D.inner _ ?_⟩
  linarith only [hnear, p.size, RingCount.radius_pos p]

private theorem deep_piece (D : FixedChart.Disk p)
    {l : T.Label} {c : Bool} {P : List T.V}
    (hr : T.IsRimOfLabel η c l P) (hout : Exits p P)
    (t : ↥p.w.support) (j : Fin 3) (hb : planeBit T l t.val j) :
    ∃ g : Excursion D P, Deep g ∧
      UsesStep g.w.support (T.triVerts t.val (j+2)) (T.triVerts t.val (j+1)) := by
  obtain ⟨hnear, hu⟩ := supported_vertex D t (j+2)
  have hv := (supported_vertex D t (j+1)).2
  obtain ⟨g, hg⟩ := cut_exists D hr.2.1 hout hu hv
    ((plane_edge hr t.val j).mp hb)
  exact ⟨g, ⟨_, (step_mem hg).1, hnear⟩, hg⟩

/-! ## Finite representatives and uniqueness of excursions -/

/-- Choose one representative of each value in the finite image.
The domain and the image are both allowed to be empty. -/
private theorem finite_representatives {α β : Type} [Fintype α]
    (f : α → β) :
    ∃ (k : ℕ) (r : Fin k → α),
      Function.Injective (fun i => f (r i)) ∧
      ∀ a : α, ∃ i : Fin k, f (r i) = f a := by
  classical
  let U : Finset β := Finset.univ.image f
  let e := (Fintype.equivFin ↥U).symm
  have hex (i : Fin (Fintype.card ↥U)) : ∃ a : α, f a = (e i).val := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (e i).property
    exact ⟨a, ha⟩
  choose r hr using hex
  refine ⟨Fintype.card ↥U, r, ?_, ?_⟩
  · intro i j hij
    apply e.injective
    apply Subtype.ext
    exact (hr i).symm.trans (hij.trans (hr j))
  · intro a
    have ha : f a ∈ U :=
      Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨f a, ha⟩
    exact ⟨i, (hr i).trans (congrArg Subtype.val hi)⟩

private def stepSet {P : List T.V} (g : Excursion D P) : Set (T.V × T.V) :=
  {e | UsesStep g.w.support e.1 e.2}

/-- A common directed step determines the label. Since the rim was
chosen once per label, both excursions then belong to the same list,
and cut uniqueness applies in both directions. -/
private theorem key_eq_of_step {s : Finset T.Label}
    {c : ↥s → Bool} {P : ↥s → List T.V}
    (hr : ∀ l : ↥s, T.IsRimOfLabel η (c l) l.val (P l))
    {a b : ↥s} (g : Excursion D (P a)) (g' : Excursion D (P b))
    {u v : T.V} (h : UsesStep g.w.support u v)
    (h' : UsesStep g'.w.support u v) :
    (a.val, stepSet g) = (b.val, stepSet g') := by
  have he : a = b := Subtype.ext
    (RingCount.edge_unique (hr a) (hr b)
      (g.follows u v h) (g'.follows u v h'))
  subst b
  have hn : (P a).Nodup := (hr a).2.1.2.1
  have hs : stepSet g = stepSet g' := by
    apply Set.ext
    intro e
    exact ⟨cut_unique hn g g' h h' e.1 e.2,
      cut_unique hn g' g h' h e.1 e.2⟩
  rw [hs]

/-- Collect exactly the excursions needed by supported plane bits.
Each selected excursion is deep, distinct indices have disjoint
directed steps, and every supported bit is recovered in its label. -/
private theorem collect_pieces (D : FixedChart.Disk p)
    {s : Finset T.Label} (c : ↥s → Bool) (P : ↥s → List T.V)
    (hr : ∀ l : ↥s, T.IsRimOfLabel η (c l) l.val (P l))
    (hout : ∀ l : ↥s, Exits p (P l)) :
    ∃ (k : ℕ) (lbl : Fin k → ↥s)
      (g : ∀ i : Fin k, Excursion D (P (lbl i))),
      (∀ i, Deep (g i)) ∧
      (∀ i i' u v, UsesStep (g i).w.support u v →
        UsesStep (g i').w.support u v → i = i') ∧
      ∀ (l : ↥s) (t : ↥p.w.support) (j : Fin 3),
        planeBit T l.val t.val j ↔
          ∃ i : Fin k, (lbl i).val = l.val ∧
            UsesStep (g i).w.support
              (T.triVerts t.val (j+2)) (T.triVerts t.val (j+1)) := by
  classical
  let I := {q : ↥s × ↥p.w.support × Fin 3 //
    planeBit T q.1.val q.2.1.val q.2.2}
  let lab (q : I) : ↥s := q.val.1
  let face (q : I) : ↥p.w.support := q.val.2.1
  let idx (q : I) : Fin 3 := q.val.2.2
  have hex (q : I) : ∃ g : Excursion D (P (lab q)), Deep g ∧
      UsesStep g.w.support
        (T.triVerts (face q).val (idx q + 2))
        (T.triVerts (face q).val (idx q + 1)) :=
    deep_piece D (hr (lab q)) (hout (lab q)) (face q) (idx q) q.property
  choose g hg hhit using hex
  let key (q : I) : T.Label × Set (T.V × T.V) :=
    ((lab q).val, stepSet (g q))
  obtain ⟨k, r, hinj, hcover⟩ := finite_representatives key
  refine ⟨k, fun i => lab (r i), fun i => g (r i),
    fun i => hg (r i), ?_, ?_⟩
  · intro i i' u v hi hi'
    apply hinj
    exact key_eq_of_step (s := s) (c := c) (P := P) hr
      (g (r i)) (g (r i')) hi hi'
  · intro l t j
    constructor
    · intro hb
      let q : I := ⟨(l, t, j), hb⟩
      obtain ⟨i, hi⟩ := hcover q
      have hl : (lab (r i)).val = l.val := congrArg Prod.fst hi
      have he : stepSet (g (r i)) = stepSet (g q) :=
        congrArg Prod.snd hi
      refine ⟨i, hl, ?_⟩
      change (T.triVerts t.val (j+2), T.triVerts t.val (j+1)) ∈
        stepSet (g (r i))
      rw [he]
      exact hhit q
    · rintro ⟨i, hl, hi⟩
      change (lab (r i)).val = l.val at hl
      rw [← hl]
      exact (plane_edge (hr (lab (r i))) t.val j).mpr
        ((g (r i)).follows _ _ hi)

/-! ## The visit conditions -/

private theorem onEdge_endpoints {P : List T.V} {u v : T.V}
    (h : RingCount.OnEdge (T := T) P u v) :
    u ∈ P ∧ v ∈ P := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact ⟨List.getElem_mem i.isLt,
    List.getElem_mem (Nat.mod_lt (i.val + 1)
      (Nat.zero_le _ |>.trans_lt i.isLt))⟩

/-- Every vertex of a piece belongs to its rim, including the terminal
vertex, which can be read from an incoming step. -/
private theorem piece_mono {P : List T.V} {l : T.Label} {c : Bool}
    (hr : T.IsRimOfLabel η c l P) (g : Excursion D P) :
    ∀ v ∈ g.w.support, η v = c := by
  intro v hv
  apply hr.2.2.1 v
  by_cases ha : v = g.a
  · have hne : v ≠ g.b := fun he => g.different (ha.symm.trans he)
    obtain ⟨w, _, hs⟩ := exists_outgoing_step g.w hv hne
    exact (onEdge_endpoints (g.follows v w hs)).1
  · obtain ⟨u, hs⟩ := incoming g.w hv ha
    exact (onEdge_endpoints (g.follows u v hs)).2

private theorem piece_near {P : List T.V} {g : Excursion D P}
    (hd : Deep g) :
    ∃ v ∈ g.w.support, ‖T.pos v - p.x‖ < 35*p.R/100 := by
  obtain ⟨v, hv, hnear⟩ := hd
  exact ⟨v, hv, by linarith only [hnear, RingCount.radius_pos p]⟩

/-- Only the upper radius bound in the definition of the ring is
needed to exclude a boundary vertex. -/
private theorem boundary_not_mem_ring (D : FixedChart.Disk p)
    {v : T.V} (hb : v ∈ D.boundary) :
    v ∉ RingCount.ring p := by
  intro hv
  unfold RingCount.ring at hv
  have hball := (Finset.mem_filter.mp hv).1
  unfold PeriodicTriangulation.ballVertsFinset at hball
  exact (not_lt_of_ge (Finset.mem_filter.mp hball).2) (D.beyond hb)

/-! ## Simultaneous tag recovery -/

private theorem recovery_of_draws {m : ℕ} {C : Fin m → Cap p}
    (H : DrawsAll D C ω) : Recovery p C ω := by
  classical
  intro η hη s hs
  have hrims (l : ↥s) : ∃ (c : Bool) (P : List T.V),
      T.IsRimOfLabel η c l.val P ∧ Exits p P :=
    hs l.val l.property
  choose c P hr hout using hrims
  obtain ⟨k, lbl, g, hd, hu, hcover⟩ :=
    collect_pieces D (s := s) c P hr hout
  let V : Visits p η k :=
    { a := fun i => (g i).a
      b := fun i => (g i).b
      walk := fun i => (g i).w
      color := fun i => c (lbl i)
      label := fun i => (lbl i).val
      mono := fun i => piece_mono (hr (lbl i)) (g i)
      near := fun i => piece_near (hd i)
      far := fun i =>
        ⟨(g i).a, SimpleGraph.Walk.start_mem_support (g i).w,
          D.beyond (g i).start⟩
      last := fun i => boundary_not_mem_ring D (g i).finish
      unique := hu }
  have hdraw (i : Fin k) : ∃ a : Fin m, draws (C a) ω (g i) :=
    H η hη (lbl i).val (c (lbl i)) (P (lbl i))
      (hr (lbl i)) (hout (lbl i)) (g i) (hd i)
  choose σ hσ using hdraw
  unfold draws at hσ
  choose L hL hstep using hσ
  refine ⟨k, V, σ, L, hL, ?_⟩
  intro l hl t
  let a : ↥s := ⟨l, hl⟩
  refine tag_recovery (T := T) (p := p) (ω := ω) (η := η) (l := l)
    (fun i => C (σ i)) L hL (hr a).1
    (Finset.univ.filter fun i => V.label i = l) t ?_ ?_
  · intro j
    constructor
    · intro hb
      obtain ⟨i, hi, hs'⟩ := (hcover a t j).mp hb
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩,
        (hstep i t j).mpr hs'⟩
    · rintro ⟨i, hi, hb⟩
      exact (hcover a t j).mpr
        ⟨i, (Finset.mem_filter.mp hi).2, (hstep i t j).mp hb⟩
  · intro i _ i' _ j hi hi'
    exact hu i i' _ _ ((hstep i t j).mp hi) ((hstep i' t j).mp hi')

end

/-- Recover all contributing excursions simultaneously using the same
cap list and uniform bounds as in the single-piece statement. -/
theorem fans_of_single {T : PeriodicTriangulation} (H : SinglePiece T) :
    TwoFans T := by
  intro δ h hδ hδh hh
  obtain ⟨M, R, hR, hpatch⟩ := H δ h hδ hδh hh
  refine ⟨M, R, hR, ?_⟩
  intro p hd hp
  obtain ⟨D, n, hn, C, hC⟩ := hpatch p hd hp
  refine ⟨n, hn, C, ?_⟩
  intro ω hω
  exact recovery_of_draws (hC ω hω)

end
end FixedChart
