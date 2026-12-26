-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Splice
public import FixedChart.OnWalk

@[expose] public section

/-! # A monochromatic connection from the block to the crosscut

The connecting walk after deletion of the fan vertex in Lemma 3.2.
Version 1.
-/

set_option autoImplicit false

open PercolationRSW SimpleGraph
open scoped Sym2

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation} {p : Patch T} {B : Frontier p}
  {A : Diagram B} {C : Cap p} {P : List T.V} {g : Excursion B.D P}
  {η ω : T.V → Bool} {i j : ℕ} {c : Bool}

/-- Delete the fan vertex from the monochromatic block and project the
remaining walk to the original disk. Its prefix up to the first contact
with the piece stays on the closed right side. -/
theorem block_link (hc : Copy A C) (hg : Deep g) (he : Extends p ω η) (hcol : C.color = c)
    {u : T.V} (hu : u ∈ A.right P g hg)
    {K : Set C.sphere.V} (hK : Block.Strong C.sphere.G K)
    (hblack : ∀ v ∈ K, C.spins ω v = c)
    (hs : C.up u ∈ K) (ha : C.up g.a ∈ K) :
    ConnectedToPiece (A.regions P g hg).side η c u := by
  have hur : u ∈ C.retained :=
    (hc.vertices u).mpr (A.included P g hg hu)
  have har : g.a ∈ C.retained :=
    (hc.vertices g.a).mpr (Or.inr g.start)
  obtain ⟨w, hw⟩ := hK (C.hub true) (C.up u) (C.up g.a) hs ha
    (C.up_ne hur true) (C.up_ne har true)
  have hwhite : C.spins ω (C.hub false) = !c := by
    simp [C.spin_hub, hcol]
  have havoid : C.hub false ∉ K := by
    intro h
    exact (Bool.not_eq_self c).mp (hwhite.symm.trans (hblack _ h))
  have hdown (v : C.sphere.V) (hv : v ∈ w.support) :
      C.down g.a v ∈ C.retained ∧ C.up (C.down g.a v) = v := by
    obtain ⟨hmem, hne⟩ := hw v hv
    refine C.down_spec g.a hne ?_
    intro h
    subst v
    exact havoid hmem
  have hstep (v z : C.sphere.V) (h : Count.UsesStep w.support v z) :
      T.G.Adj (C.down g.a v) (C.down g.a z) ∧
        s(C.down g.a v, C.down g.a z) ∈ A.edges := by
    obtain ⟨hv, hz⟩ := step_mem h
    obtain ⟨hvr, hev⟩ := hdown v hv
    obtain ⟨hzr, hez⟩ := hdown z hz
    apply (hc.edges _ hvr _ hzr).mp
    rw [hev, hez]
    exact step_adjacency w h
  have hproj := project_walk (J := T.G) w (C.down g.a)
    (fun v z h => (hstep v z h).1)
  rw [C.down_up g.a hur, C.down_up g.a har] at hproj
  obtain ⟨q, hq⟩ := hproj
  refine connection_of_walk (A.regions P g hg).side (A.right P g hg) A.edges
    (A.cross P g hg) (A.included P g hg) q ?_ hu g.w.start_mem_support ?_
  · intro x hx
    rw [hq] at hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hr, hup⟩ := hdown v hv
    have hb := B.D.outer _ ((hc.vertices _).mp hr)
    have hd : ‖T.pos (C.down g.a v) - p.x‖ ≤ p.R + 3 * p.d := by
      linarith only [hb, p.edges, T.dMax_pos]
    rw [he.2 _ hd, ← C.spin_up ω hr, hup]
    exact hblack v (hw v hv).1
  · intro x y hxy
    rw [hq] at hxy
    obtain ⟨v, z, h, rfl, rfl⟩ :=
      (mapped_step w.support (C.down g.a) x y).mp hxy
    exact (hstep v z h).2

end
end FixedChart
