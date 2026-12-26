-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Circuit
public import FixedChart.Facade
public import FixedChart.Ear
public import FixedChart.Hub

@[expose] public section

/-! # The boundary of the block at an edge to the opposite color
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Block
variable {S : FiniteSphericalTriangulation} {h w : S.V} {c : Bool} {ω : S.V → Bool}
  {Q : Cycle S.G h} {m : Mark S h w}

/-- A cycle extends to a maximal block in its color class. A bypass
would add an ear to this block. Once that ear is in the block,
its first edge contradicts the two distinct incident faces. -/
theorem marked_facet (hf : FaceTheorem S) (hr : RimCriterion S)
    (Q : Cycle S.G h) (m : Mark S h w) (hQ : ∀ u ∈ Q.points, ω u = c)
    (hw : ω w = !c) : Nonempty (Facet Q m ω c) := by
  let A := {x | ω x = c}
  obtain ⟨K,hK,hm⟩ := exists_block Q.strong (show Q.points ⊆ A from fun _ => hQ _)
  have hex : w ∉ K := fun ht => (Bool.not_eq_self c).mp (hw.symm.trans (hm.1 ht))
  have h3 : atLeastThree S K := by
    obtain ⟨a,ha,b,hb,d,hd,H⟩ := Q.three
    exact ⟨a,hK ha,b,hK hb,d,hK hd,H⟩
  have htt : m.t ∈ face S K m.t := Relation.ReflTransGen.refl
  obtain ⟨hno,hcycle⟩ := hf K hm.2.1 h3 m.t
  obtain ⟨P,hP,hb⟩ := hcycle h (hK (Or.inl rfl)) ⟨m.t,htt,m.j+1,m.edge.2⟩
  have hwhite : w ∉ P.points ∧ incident S (face S K m.t) w :=
    ⟨fun hw' => hex (hP hw'),m.t,htt,m.j+2,m.edge.1⟩
  have hL := hr ω c h P (face S K m.t) hb (fun _ hh => hm.1 (hP hh))
    ⟨w,hwhite.1,hwhite.2,hw⟩
  obtain ⟨l,hl,hstep⟩ := hL (by
    rintro ⟨a,ha,b,hb',hne,q,hq,hcol,_,hedges⟩
    have hall := hm.ear (hP ha) (hP hb') hne q hq (fun v hv => hcol v hv)
    obtain ⟨u,_,hu⟩ := Count.exists_outgoing_step q q.start_mem_support hne
    exact hno _ (hP ha) _ (hall u (step_mem hu).2) (hedges _ _ hu))
  exact ⟨⟨K,hm,hK,P,hP,hb,l,hl,hstep⟩⟩

theorem Facet.right (F : Facet Q m ω c) {U : Set S.F}
    (hu : ∀ x y, Q.step x y ↔ boundary S U x y) (ht : m.t ∈ U) :
    face S F.K m.t ⊆ U :=
  face_subset_of_cycle S Q U hu F.contains ht

theorem Facet.opposite (F : Facet Q m ω c) (hw : ω w = !c) :
    (S.oppSpoke (m.t,m.j)).1 ∈ face S F.K m.t := by
  refine face_across S m.j Relation.ReflTransGen.refl (Or.inl ?_)
  rw [m.edge.1]
  exact fun hh => (Bool.not_eq_self c).mp (hw.symm.trans (F.block.1 hh))

theorem Facet.exits (F : Facet Q m ω c) {U : Set S.F}
    (hu : ∀ x y, Q.step x y ↔ boundary S U x y) (ht : m.t ∈ U)
    {v : ℕ → S.V} {N : ℕ} (s : Sweep S h U v N m.t true) :
    ∃ k ≤ N, v k = F.P.a := by
  obtain ⟨k,hk,hstep⟩ := s.transition (show m.t ∈ face S F.K m.t from Relation.ReflTransGen.refl)
    (F.right hu ht)
  exact ⟨k,hk,(F.P.out_iff _).mp ((F.bounds _ _).mpr hstep)⟩

theorem Facet.returns (F : Facet Q m ω c) (hw : ω w = !c) {U : Set S.F}
    (hu : ∀ x y, Q.step x y ↔ boundary S U x y) (ht : m.t ∈ U)
    {v : ℕ → S.V} {N : ℕ} (s : Sweep S h U v N (S.oppSpoke (m.t,m.j)).1 false) :
    ∃ k ≤ N, v k = F.P.b := by
  obtain ⟨k,hk,hstep⟩ := s.transition (F.opposite hw) (F.right hu ht)
  exact ⟨k,hk,(F.P.in_iff _).mp ((F.bounds _ _).mpr hstep)⟩

end Block

end
end FixedChart
