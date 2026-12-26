-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Frontier

@[expose] public section

/-! # Boundary walks in the two end intervals of a sector

Cyclic interval walks and the length exclusion for Lemma 3.2.
Version 1.
-/

set_option autoImplicit false

open BulkTransport PercolationRSW SimpleGraph

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation} {p : Patch T}
  {B : Frontier p} {P : List T.V} {g : Excursion B.D P}

/-- A singleton support contains no directed step. -/
private theorem sector_no_step {V : Type} {a x y : V} :
    ¬ Count.UsesStep [a] x y := by
  rintro ⟨l, r, he⟩
  have hlen := congrArg List.length he
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  omega

/-- A boundary edge supported by the side gives a supported one-edge walk. -/
private theorem sector_edge_supported {S : Set T.F} {u v : T.V}
    (e : T.G.Adj u v) (hs : sideEdge T S u v) :
    supported T S (Walk.cons e Walk.nil).support := by
  intro t j ht
  apply hs t j
  simp only [traversed, usesStep_cons_iff, Walk.support_nil,
    sector_no_step, or_false] at ht
  rcases ht with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · exact Or.inl ⟨hu.symm, hv.symm⟩
  · exact Or.inr ⟨hv.symm, hu.symm⟩

/-- Follow a closed interval of sector offsets in positive order.
The center of the distance bound may be either endpoint of the sector. -/
private theorem sector_walk (I : Sector B g) (s n : ℕ)
    (hn : s + n ≤ I.len) {a : T.V} {d : ℝ}
    (h : ∀ i, s ≤ i → i ≤ s + n →
      ‖T.pos (I.atPos i) - T.pos a‖ ≤ d) :
    ∃ w : T.G.Walk (I.atPos s) (I.atPos (s + n)),
      supported T I.side.cells w.support ∧
      ∀ v ∈ w.support, v ∈ B.D.boundary ∧ ‖T.pos v - T.pos a‖ ≤ d := by
  revert hn h
  induction n with
  | zero =>
    intro _ h
    refine ⟨Walk.nil, ?_, ?_⟩
    · intro t j ht
      rw [Walk.support_nil] at ht
      exact False.elim (ht.elim sector_no_step sector_no_step)
    · intro v hv
      rw [Walk.support_nil, List.mem_singleton] at hv
      subst v
      exact ⟨B.at_mem (I.start + s), h s le_rfl le_rfl⟩
  | succ n ih =>
    intro hn h
    obtain ⟨w, hw, hm⟩ := ih (by omega)
      (fun i hsi hi => h i hsi (by omega))
    have e : T.G.Adj (I.atPos (s + n)) (I.atPos (s + n + 1)) :=
      cycleVertex_adj (T := T) B.simple (I.start + (s + n))
    have he : supported T I.side.cells (Walk.cons e Walk.nil).support :=
      sector_edge_supported (T := T) e (I.outsideEdges (s + n) (by omega))
    refine ⟨w.append (Walk.cons e Walk.nil), supported_append hw he, ?_⟩
    intro v hv
    rw [Walk.mem_support_append_iff] at hv
    rcases hv with hv | hv
    · exact hm v hv
    · rw [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hm _ w.end_mem_support
      · exact ⟨B.at_mem (I.start + (s + n + 1)),
          h (s + n + 1) (by omega) le_rfl⟩

/-- The initial boundary interval gives a window based at the first
endpoint of the directed piece. -/
theorem Sector.from_start (I : Sector B g) {j : ℕ} (hj : j ≤ I.len)
    {d : ℝ} (h : ∀ i ≤ j, ‖T.pos (I.atPos i) - T.pos g.a‖ ≤ d) :
    ∃ w : T.G.Walk g.a (I.atPos j), Window I.side w d := by
  have hw := sector_walk I 0 j (by omega) (a := g.a) (d := d)
    (fun i _ hi => h i (by omega))
  rw [Nat.zero_add, show I.atPos 0 = g.a from I.first] at hw
  obtain ⟨w, hs, hm⟩ := hw
  exact ⟨w, hs, fun v hv => (hm v hv).1, fun v hv => (hm v hv).2⟩

/-- Reverse the final boundary interval to obtain a window based at
the last endpoint of the directed piece. -/
theorem Sector.from_end (I : Sector B g) {j : ℕ} (hj : j ≤ I.len)
    {d : ℝ} (h : ∀ i, j ≤ i → i ≤ I.len →
      ‖T.pos (I.atPos i) - T.pos g.b‖ ≤ d) :
    ∃ w : T.G.Walk g.b (I.atPos j), Window I.side w d := by
  have hadd : j + (I.len - j) = I.len := by omega
  have hw := sector_walk I j (I.len - j) (by omega) (a := g.b) (d := d)
    (fun i hji hi => h i hji (by omega))
  rw [hadd, show I.atPos I.len = g.b from I.last] at hw
  obtain ⟨w, hs, hm⟩ := hw
  have hrev (v : T.V) (hv : v ∈ w.reverse.support) :=
    hm v (by simpa only [Walk.support_reverse, List.mem_reverse] using hv)
  exact ⟨w.reverse, supported_reverse hs,
    fun v hv => (hrev v hv).1, fun v hv => (hrev v hv).2⟩

variable {ω η : T.V → Bool} {c : Bool} {l : T.Label} {δ h : ℝ}

/-- A deep piece forces its sector to be long enough for the two
end intervals in the cyclic partition to be disjoint. -/
theorem Sector.long (I : Sector B g) (hc : VertexCovered T)
    (par : PlaneParity T) (rims : ComponentRimsStatement T)
    (hr : T.IsRimOfLabel η c l P) (he : Exits p P) (hg : Deep g)
    (H : Good B.D ω η δ h) :
    2 * (δ * p.R) < (I.len : ℝ) * p.d := by
  by_contra! hlen
  have hscale : (I.len : ℝ) * p.d ≤ 4 * δ * p.R := by
    rw [mul_assoc]
    linarith only [hlen, mul_pos H.fine (RingCount.radius_pos p)]
  have hnear (i : ℕ) (hi : i ≤ I.len) :
      ‖T.pos (I.atPos i) - T.pos g.a‖ ≤ 4 * δ * p.R := by
    rw [← I.first]
    exact (cycle_segment_dist (T := T) B.simple p.edges I.start hi).trans hscale
  have hw := I.from_start (j := I.len) (d := 4 * δ * p.R) le_rfl hnear
  rw [show I.atPos I.len = g.b from I.last] at hw
  obtain ⟨w, hw⟩ := hw
  exact no_short_side hc par rims hr he I.side hg H hw

end
end FixedChart
