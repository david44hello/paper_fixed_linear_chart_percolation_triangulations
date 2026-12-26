-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Splice
public import FixedChart.OnWalk

@[expose] public section

/-! # Projection of the marked facial path to the original disk

The portion of the facial cycle away from the marked hub projects
to a simple monochromatic path on the closed right side. Its directed
steps are exactly the original edges carrying the spherical label.
Version 1.
-/

set_option autoImplicit false

open PercolationRSW

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation} {p : Patch T} {B : Frontier p} {A : Diagram B}
  {C : Cap p} {P : List T.V} {g : Excursion B.D P} {η ω : T.V → Bool}
  {i j : ℕ} {c : Bool}

private theorem project_face_identifies {u : C.sphere.V} {x : T.V}
    (h : C.identifies u x) : x ∈ C.retained ∧ u = C.up x := by
  obtain ⟨v, rfl, hv⟩ := h
  exact ⟨v.property, C.vertex.injective (hv.trans (C.vertex_up v.property).symm)⟩

/-- Project the ordinary portion of a cycle and characterize its steps
by the cycle steps with two retained endpoints. -/
private theorem project_ordinary_path (hc : Copy A C) (a : T.V)
    (q : Block.Cycle C.sphere.G (C.hub true))
    (hdown : ∀ z ∈ q.path.support,
      C.down a z ∈ C.retained ∧ C.up (C.down a z) = z) :
    ∃ w : T.G.Walk (C.down a q.a) (C.down a q.b), w.IsPath ∧
      w.support = q.path.support.map (C.down a) ∧
      ∀ u v, Count.UsesStep w.support u v ↔
        u ∈ C.retained ∧ v ∈ C.retained ∧ q.step (C.up u) (C.up v) := by
  have hadj (u v : C.sphere.V) (h : Count.UsesStep q.path.support u v) :
      T.G.Adj (C.down a u) (C.down a v) := by
    obtain ⟨hu, eu⟩ := hdown u (step_mem h).1
    obtain ⟨hv, ev⟩ := hdown v (step_mem h).2
    have h' : C.sphere.G.Adj (C.up (C.down a u)) (C.up (C.down a v)) := by
      rw [eu, ev]
      exact step_adjacency q.path h
    exact ((hc.edges _ hu _ hv).mp h').1
  have hinj : Set.InjOn (C.down a) {z | z ∈ q.path.support} := by
    intro u hu v hv h
    exact (hdown u hu).2.symm.trans ((congrArg C.up h).trans (hdown v hv).2)
  obtain ⟨w, hw, hp⟩ :=
    project_path (J := T.G) q.path (C.down a) hadj q.simple hinj
  refine ⟨w, hp, hw, ?_⟩
  intro u v
  rw [hw, mapped_step]
  constructor
  · rintro ⟨s, t, hst, rfl, rfl⟩
    obtain ⟨hs, es⟩ := hdown s (step_mem hst).1
    obtain ⟨ht, et⟩ := hdown t (step_mem hst).2
    refine ⟨hs, ht, ?_⟩
    rw [es, et]
    exact Or.inr (Or.inr hst)
  · rintro ⟨hu, hv, h⟩
    refine ⟨C.up u, C.up v, ?_, C.down_up a hu, C.down_up a hv⟩
    rcases h with h | h | h
    · exact (C.up_ne hu true h.1).elim
    · exact (C.up_ne hv true h.2).elim
    · exact h

/-- The facial path between the two fan rays lies on the closed right
side of the piece and preserves every directed original tag. -/
theorem project_face (hc : Copy A C) (hg : Deep g) (he : Extends p ω η) (hcol : C.color = c)
    (R : FanRegion (A.regions P g hg) C i j)
    {Q : Block.Cycle C.sphere.G (C.hub true)} (F : Block.Facet Q R.mark (C.spins ω) c)
    (hb : ∀ u v, Q.step u v ↔ Block.boundary C.sphere R.U u v)
    {x y : T.V} (hx : x ∈ C.retained) (hy : y ∈ C.retained)
    (ha : C.up x = F.P.a) (hd : C.up y = F.P.b) :
    ∃ w : T.G.Walk x y, w.IsPath ∧ Along (A.regions P g hg).side η c w ∧
      (∀ u v, C.originalEdge F.label u v ↔ Count.UsesStep w.support u v) := by
  have hcolor (z : C.sphere.V) (hz : z ∈ F.P.path.support) :
      C.spins ω z = c :=
    F.block.1 (F.inBlock (Or.inr hz))
  have hdown (z : C.sphere.V) (hz : z ∈ F.P.path.support) :
      C.down g.a z ∈ C.retained ∧ C.up (C.down g.a z) = z := by
    apply C.down_spec g.a
    · rintro rfl
      exact F.P.avoids hz
    · rintro rfl
      have hw : C.spins ω (C.hub false) = !c := by
        simp [C.spin_hub, hcol]
      exact (Bool.not_eq_self c).mp (hw.symm.trans (hcolor _ hz))
  rw [← C.down_up g.a hx, ← C.down_up g.a hy, ha, hd]
  obtain ⟨w, hp, hw, hstep⟩ := project_ordinary_path hc g.a F.P hdown
  have hmem (u : T.V) (hu : u ∈ w.support) :
      u ∈ B.D.inside ∪ B.D.boundary ∧ η u = c := by
    rw [hw] at hu
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
    obtain ⟨hr, hup⟩ := hdown z hz
    have hin := (hc.vertices _).mp hr
    have hagree : η (C.down g.a z) = ω (C.down g.a z) :=
      he.2 _ (by linarith only [B.D.outer _ hin, p.edges, T.dMax_pos])
    refine ⟨hin, ?_⟩
    rw [hagree, ← C.spin_up ω hr, hup]
    exact hcolor z hz
  have hside (u v : T.V) (huv : Count.UsesStep w.support u v) :
      sideEdge T (A.regions P g hg).side.cells u v := by
    obtain ⟨hu, hv, hs⟩ := (hstep u v).mp huv
    obtain ⟨t, k, htk, ht, _⟩ := (F.bounds _ _).mp hs
    exact R.inherited u hu v hv t (F.right hb R.marked ht) k htk
  refine ⟨w, hp, ⟨?_, fun u hu => (hmem u hu).1, fun u hu => (hmem u hu).2⟩, ?_⟩
  · intro t k h
    rcases h with h | h
    · exact hside _ _ h t k (Or.inl ⟨rfl, rfl⟩)
    · exact hside _ _ h t k (Or.inr ⟨rfl, rfl⟩)
  · intro u v
    rw [hstep u v]
    constructor
    · rintro ⟨s, t, hs, ht, htag⟩
      obtain ⟨hu, eu⟩ := project_face_identifies hs
      obtain ⟨hv, ev⟩ := project_face_identifies ht
      refine ⟨hu, hv, ?_⟩
      rw [← eu, ← ev]
      exact (F.tags s t).mp htag
    · rintro ⟨hu, hv, hs⟩
      exact ⟨C.up u, C.up v, C.identifies_up hu, C.identifies_up hv,
        (F.tags _ _).mpr hs⟩

end
end FixedChart
