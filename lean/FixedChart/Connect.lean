-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Landing
public import FixedChart.SimpleArms

@[expose] public section

/-! # Connections within a closed side of a disk
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open SimpleGraph
open _root_.FixedChart.Count
variable {T : PeriodicTriangulation} {p : Patch T} {D : FixedChart.Disk p}
  {P : List T.V} {g : Excursion D P} {η : T.V → Bool} {c : Bool} {R : RightSide g}
  {a b u v z : T.V} {q : T.G.Walk a b}

structure Along (R : RightSide g) (η : T.V → Bool) (c : Bool) (q : T.G.Walk a b) : Prop where
  side : supported T R.cells q.support
  body : ∀ t ∈ q.support, t ∈ D.inside ∪ D.boundary
  color : ∀ t ∈ q.support, η t = c

theorem Along.restrict (h : Along R η c q) {w : T.G.Walk u v}
    (hs : w.support ⊆ q.support)
    (he : ∀ x y, Count.UsesStep w.support x y → Count.UsesStep q.support x y) :
    Along R η c w :=
  ⟨fun _ _ htt => h.side _ _ (htt.imp (he _ _) (he _ _)),
    fun _ h' => h.body _ (hs h'),fun _ h' => h.color _ (hs h')⟩

theorem Along.bypass (h : Along R η c q) : Along R η c q.bypass :=
  h.restrict q.support_bypass_subset_support (fun _ _ => Collar.step_of_bypass q)

theorem Along.reverse (h : Along R η c q) : Along R η c q.reverse :=
  ⟨supported_reverse h.side,fun t ht => h.body t (by simpa using ht),
    fun t ht => h.color t (by simpa using ht)⟩

theorem Along.append (h : Along R η c q) {w : T.G.Walk b v} (h' : Along R η c w) :
    Along R η c (q.append w) := by
  refine ⟨supported_append h.side h'.side,?_,?_⟩
  · intro t ht
    rw [Walk.mem_support_append_iff] at ht
    exact ht.elim (h.body t) (h'.body t)
  · intro t ht
    rw [Walk.mem_support_append_iff] at ht
    exact ht.elim (h.color t) (h'.color t)

def Contact (g : Excursion D P) (q : T.G.Walk a z) : Prop :=
  z ∈ g.w.support ∧ ∀ t ∈ q.support, t ∈ g.w.support → t = z

def ConnectedToPiece (R : RightSide g) (η : T.V → Bool) (c : Bool) (u : T.V) : Prop :=
  ∃ (z : T.V) (q : T.G.Walk u z), Along R η c q ∧ Contact g q

theorem ConnectedToPiece.join (h : ConnectedToPiece R η c a) (hw : Along R η c q)
    (hmiss : ∀ u ∈ q.support, u ∉ g.w.support) :
    ∃ (z : T.V) (A : T.G.Walk a z) (B : T.G.Walk b z), A.IsPath ∧ B.IsPath ∧
      Along R η c A ∧ Along R η c B ∧ Contact g A ∧ Contact g B := by
  obtain ⟨z,A,hA,hz,ha⟩ := h
  let B := q.reverse.append A
  refine ⟨z,A.bypass,B.bypass,A.bypass_isPath,B.bypass_isPath,hA.bypass,
    (hw.reverse.append hA).bypass,⟨hz,fun v hv => ha v (A.support_bypass_subset_support hv)⟩,
    hz,?_⟩
  intro t ht hg
  have hh := B.support_bypass_subset_support ht
  unfold B at hh
  rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hh
  exact ha t (hh.resolve_left fun h => hmiss _ h hg) hg

end
end FixedChart
