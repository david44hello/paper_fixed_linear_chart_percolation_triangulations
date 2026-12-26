-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Annulus
public import PercolationRSW.PlanarGeometry

@[expose] public section

/-! # Trimming a monochromatic walk to the finite annulus -/

set_option autoImplicit false

open BulkTransport PercolationRSW SimpleGraph
open scoped Classical

namespace FixedChart
noncomputable section
namespace RingCount

/-- A monochromatic walk from inside the inner radius to beyond the
outer radius supports a crossing in the finite annular graph. -/
theorem walk_crosses {T : PeriodicTriangulation} (hc : VertexCovered T)
    {p : Patch T} {c : Bool} {ω : T.V → Bool} {a b : T.V}
    (w : T.G.Walk a b) (hcol : ∀ v ∈ w.support, ω v = c)
    (ha : ‖T.pos a - p.x‖ < 35*p.R/100)
    (hb : 91*p.R/100 < ‖T.pos b - p.x‖) :
    Count.Crosses (graph p c ω) (inner p) (outer p)
      {v | v.val ∈ w.support} := by
  have hR := radius_pos p
  by_contra hno
  -- In the absence of a crossing, every suffix starting within the
  -- outer radius must start in the ring and connect to the outer strip.
  have htrim : ∀ {u v : T.V} (q : T.G.Walk u v),
      (∀ z ∈ q.support, z ∈ w.support) →
      91*p.R/100 < ‖T.pos v - p.x‖ →
      ‖T.pos u - p.x‖ ≤ 91*p.R/100 →
      ∃ hu : u ∈ ring p, ∃ y ∈ outer p,
        ∃ t : (graph p c ω).Walk ⟨u, hu⟩ y,
          ∀ z ∈ t.support, z.val ∈ w.support := by
    intro u v q
    induction q with
    | nil =>
      intro _ hfar hu
      exact (not_lt_of_ge hu hfar).elim
    | @cons u v b' huv q ih =>
      intro hs hfar hu
      have huw : u ∈ w.support :=
        hs u (Walk.start_mem_support (Walk.cons huv q))
      have htri : ‖T.pos v - p.x‖ ≤
          ‖T.pos v - T.pos u‖ + ‖T.pos u - p.x‖ := by
        simpa only [dist_eq_norm] using dist_triangle (T.pos v) (T.pos u) p.x
      have hstep : ‖T.pos v - p.x‖ ≤ p.R/100 + ‖T.pos u - p.x‖ := by
        linarith only [htri, T.edge_dist_le_dMax huv.symm, p.edges, p.size]
      rcases lt_or_ge (91*p.R/100) ‖T.pos v - p.x‖ with hv | hv
      · -- The step exits the ring, so its initial vertex is in the outer strip.
        have hu89 : 89*p.R/100 ≤ ‖T.pos u - p.x‖ := by
          linarith only [hR, hstep, hv]
        have hur : u ∈ ring p :=
          (ring_mem hc p u).mpr ⟨by linarith only [hR, hu89], hu⟩
        refine ⟨hur, ⟨u, hur⟩, hu89, Walk.nil, ?_⟩
        intro z hz
        simp only [Walk.support_nil, List.mem_singleton] at hz
        subst z
        exact huw
      · have hsub : ∀ z ∈ q.support, z ∈ w.support :=
          fun z hz => hs z (List.mem_cons_of_mem _ hz)
        obtain ⟨hvr, y, hy, t, ht⟩ := ih hsub hfar hv
        -- A suffix starting in the inner strip would already give a crossing.
        have hv37 : 37*p.R/100 < ‖T.pos v - p.x‖ := by
          apply not_le.mp
          intro hin
          exact hno ⟨⟨v, hvr⟩, hin, y, hy, t, ht⟩
        have hur : u ∈ ring p :=
          (ring_mem hc p u).mpr ⟨by linarith only [hR, hstep, hv37], hu⟩
        have hadj : (graph p c ω).Adj ⟨u, hur⟩ ⟨v, hvr⟩ :=
          ⟨huv, hcol u huw, hcol v (hsub v (Walk.start_mem_support q))⟩
        refine ⟨hur, y, hy, Walk.cons hadj t, ?_⟩
        intro z hz
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact huw
        · exact ht z hz
  obtain ⟨har, _⟩ :=
    htrim w (fun _ hz => hz) hb (by linarith only [ha, hR])
  exact (not_lt_of_ge ((ring_mem hc p a).mp har).1) ha

end RingCount
end
end FixedChart
