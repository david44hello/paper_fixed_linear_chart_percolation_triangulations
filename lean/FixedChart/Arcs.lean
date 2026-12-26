-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Charge
public import FixedChart.Tight

@[expose] public section

/-!
# Simultaneous excursion bound of Lemma 4.1

The crossing witness may use either orientation. The outgoing step
charged at a separator vertex always belongs to the original walk.
Distinct excursions of the same rim may have distinct indices.

Version 1.
-/

set_option autoImplicit false

open MeasureTheory BulkTransport PercolationRSW SimpleGraph
open scoped Classical

namespace FixedChart
noncomputable section
namespace RingCount

variable {T : PeriodicTriangulation}

/-- The simultaneous bound depends only on the colors of the ring. -/
theorem count_eq_on_ring (Δ : ℕ) (p : Patch T) {ω ξ : T.V → Bool}
    (h : ∀ v ∈ ring p, ω v = ξ v) :
    count Δ p ω = count Δ p ξ := by
  unfold count
  rw [packing_eq p true h, packing_eq p false h]

section Arcs

variable {p : Patch T} {ω η : T.V → Bool}
variable {Δ : ℕ} {slot : T.V → T.V → Fin Δ}
variable {ι : Type} [Finite ι] {a b : ι → T.V}

/-- A family of directed excursions visiting both sides of the ring.
The visits can occur in either order. Only the final vertex must lie
off the ring, so every visited ring vertex has an outgoing step in
the original orientation. -/
theorem charge_arcs_of_visits (hc : VertexCovered T)
    (hinj : ∀ v u w, T.G.Adj v u → T.G.Adj v w → slot v u = slot v w → u = w)
    (he : Extends p ω η) (color : ι → Bool)
    (w : ∀ i, T.G.Walk (a i) (b i))
    (hcol : ∀ i, ∀ v ∈ (w i).support, η v = color i)
    (hin : ∀ i, ∃ u ∈ (w i).support, ‖T.pos u - p.x‖ < 35*p.R/100)
    (hout : ∀ i, ∃ v ∈ (w i).support, 91*p.R/100 < ‖T.pos v - p.x‖)
    (hend : ∀ i, b i ∉ ring p)
    (hdisj : ∀ i j u v, Count.UsesStep (w i).support u v →
      Count.UsesStep (w j).support u v → i = j) :
    Nat.card ι ≤ count Δ p ω := by
  let U (i : ι) : Set ↥(ring p) := {v | v.val ∈ (w i).support}
  have hcross (i : ι) :
      Count.Crosses (graph p (color i) η) (inner p) (outer p) (U i) := by
    obtain ⟨x, hx, hx'⟩ := hin i
    obtain ⟨y, hy, hy'⟩ := hout i
    obtain ⟨q, hsub⟩ :=
      walk_between_vertices (isVertexWalk_of_walk (w i)) hx hy
    obtain ⟨u, hu, v, hv, r, hr⟩ :=
      walk_crosses hc (p := p) (ω := η) (c := color i) q
        (fun z hz => hcol i z (hsub z hz)) hx' hy'
    exact ⟨u, hu, v, hv, r, fun z hz => hsub z.val (hr z hz)⟩
  -- Choose steps on the original walks, independently of the
  -- orientation used to witness the crossings.
  have hnext (i : ι) (v : ↥(ring p)) (hv : v ∈ U i) :
      ∃ u, T.G.Adj v.val u ∧ Count.UsesStep (w i).support v.val u := by
    refine Count.exists_outgoing_step (x := v.val) (w i) hv ?_
    intro hvb
    exact hend i (hvb ▸ v.property)
  choose dest hadj hstep using hnext
  have hbound (s : Finset ι) (c : Bool) (hs : ∀ i ∈ s, color i = c) :
      s.card ≤ Δ * packing p c η := by
    have hscross (i : ↥s) :
        Count.Crosses (graph p c η) (inner p) (outer p) (U i.val) := by
      rw [← hs i.val i.property]
      exact hcross i.val
    have hle := Count.card_le_of_slots (fun i : ↥s => U i.val) hscross
      (fun i v hv => slot v.val (dest i.val v hv)) (by
        intro i j v hi hj h
        have hu := hinj _ _ _ (hadj i.val v hi) (hadj j.val v hj) h
        apply Subtype.ext
        exact hdisj i.val j.val v.val _ (hstep i.val v hi)
          (hu.symm ▸ hstep j.val v hj))
    simpa only [packing, Nat.card_eq_fintype_card, Fintype.card_coe] using hle
  letI : Fintype ι := Fintype.ofFinite ι
  rw [← count_eq_on_ring Δ p (ring_agree hc he)]
  unfold count
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  apply Count.card_le_twoColorBound (Finset.univ : Finset ι)
    (fun i => color i = true)
  · apply hbound
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  · apply hbound
    intro i hi
    exact Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2

/-- Lemma 4.1 for a finite family of monochromatic walks from inside
the inner radius to beyond the outer radius. The same bound works
for every admissible extension and every such family. -/
theorem charge_arcs (hc : VertexCovered T)
    (hinj : ∀ v u w, T.G.Adj v u → T.G.Adj v w → slot v u = slot v w → u = w)
    (he : Extends p ω η) (color : ι → Bool)
    (w : ∀ i, T.G.Walk (a i) (b i))
    (hcol : ∀ i, ∀ v ∈ (w i).support, η v = color i)
    (hin : ∀ i, ‖T.pos (a i) - p.x‖ < 35*p.R/100)
    (hout : ∀ i, 91*p.R/100 < ‖T.pos (b i) - p.x‖)
    (hdisj : ∀ i j u v, Count.UsesStep (w i).support u v →
      Count.UsesStep (w j).support u v → i = j) :
    Nat.card ι ≤ count Δ p ω := by
  refine charge_arcs_of_visits hc hinj he color w hcol ?_ ?_ ?_ hdisj
  · exact fun i => ⟨a i, Walk.start_mem_support (w i), hin i⟩
  · exact fun i => ⟨b i, Walk.end_mem_support (w i), hout i⟩
  · intro i hb
    exact (not_lt_of_ge ((ring_mem hc p (b i)).mp hb).2) (hout i)

end Arcs

/-- Lemma 4.1 with the uniform exponential tail. A single integer
depending only on the collar colors bounds all finite families of
directed excursions in every admissible extension. -/
theorem exists_arc_bound (hc : VertexCovered T)
    (rsw : AllScalesRSWStatement T)
    (bk : ReimerInequality T PeriodicTriangulation.halfParam) :
    ∃ N : Patch T → (T.V → Bool) → ℕ,
      (∀ (p : Patch T) (ω ξ : T.V → Bool),
        (∀ v, p.R/3 < ‖T.pos v - p.x‖ → ‖T.pos v - p.x‖ ≤ p.R + 3*p.d →
          ω v = ξ v) → N p ω = N p ξ) ∧
      (∀ (p : Patch T) (ω η : T.V → Bool), Extends p ω η →
        ∀ (ι : Type) [Finite ι] (color : ι → Bool) (a b : ι → T.V)
          (w : ∀ i, T.G.Walk (a i) (b i)),
          (∀ i, ∀ v ∈ (w i).support, η v = color i) →
          (∀ i, ∃ u ∈ (w i).support, ‖T.pos u - p.x‖ < 35*p.R/100) →
          (∀ i, ∃ v ∈ (w i).support, 91*p.R/100 < ‖T.pos v - p.x‖) →
          (∀ i, b i ∉ ring p) →
          (∀ i j u v, Count.UsesStep (w i).support u v →
            Count.UsesStep (w j).support u v → i = j) →
          Nat.card ι ≤ N p ω) ∧
      (∃ R C c : ℝ, 0 < R ∧ 0 < C ∧ 0 < c ∧ ∀ (p : Patch T), R ≤ p.R →
        ∀ n : ℕ, T.critMeasure.real {ω | n < N p ω} ≤
          C * Real.exp (-c * (n : ℝ))) := by
  obtain ⟨Δ, slot, _, hinj⟩ := degree_slots T
  refine ⟨count Δ, ?_, ?_, count_tail rsw bk Δ⟩
  · intro p ω ξ h
    apply count_eq_on_ring
    intro v hv
    obtain ⟨hi, ho⟩ := (ring_mem hc p v).mp hv
    apply h v
    · linarith only [hi, radius_pos p]
    · linarith only [ho, radius_pos p, p.edges, T.dMax_pos]
  · intro p ω η he ι _ color a b w hcol hin hout hend hdisj
    exact charge_arcs_of_visits hc hinj he color w hcol hin hout hend hdisj

end RingCount
end
end FixedChart
