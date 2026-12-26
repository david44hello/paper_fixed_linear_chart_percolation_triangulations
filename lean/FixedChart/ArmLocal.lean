-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Finite
public import PercolationRSW.PlanarGeometry

@[expose] public section

/-! # Locality of the one-arm flag
Section 5, version 1. -/

set_option autoImplicit false

open BulkTransport PercolationRSW
open scoped Classical

namespace FixedChart
noncomputable section

/-- An arm of either color across the annulus about the child center. -/
def armFlag {T : PeriodicTriangulation} (p q : Patch T) : Set (T.V → Bool) :=
  {η | ∃ c : Bool, η ∈ armEvent T (fun _ : Fin 1 => c) q.x (2 * q.R) (p.R / 2)}

/-- Every vertex of an arm lies in the annulus enlarged by two edge
lengths at each end, including when the arm has only two vertices. -/
private theorem arm_vertex_bounds {T : PeriodicTriangulation}
    {c : Bool} {x : ℂ} {r R : ℝ} {ω : T.V → Bool} {l : List T.V}
    (hr : r ≤ R) (ha : IsArmIn T Set.univ c x r R ω l) :
    ∀ v ∈ l, r - 2 * T.dMax ≤ ‖T.pos v - x‖ ∧
      ‖T.pos v - x‖ ≤ R + 2 * T.dMax := by
  rcases ha with ⟨hlen, _, hwalk, _, hint, hstart, hend⟩
  have hd := T.dMax_nonneg
  have hedge {u v : T.V} (huv : T.G.Adj u v) :
      ‖T.pos u - x‖ ≤ T.dMax + ‖T.pos v - x‖ := by
    have htri : ‖T.pos u - x‖ ≤ ‖T.pos u - T.pos v‖ + ‖T.pos v - x‖ := by
      simpa only [dist_eq_norm] using dist_triangle (T.pos u) (T.pos v) x
    exact htri.trans (add_le_add (T.edge_dist_le_dMax huv) le_rfl)
  -- Every vertex except the last satisfies the upper bound with one edge.
  have hupper (k : ℕ) (hk : k + 1 < l.length) :
      ‖T.pos l[k] - x‖ ≤ R + T.dMax := by
    by_cases hk0 : k = 0
    · subst k
      rcases hstart with ⟨u, hu_eq | hu_adj, hu_lt⟩
      · rw [← hu_eq]
        linarith only [hr, hd, hu_lt]
      · linarith only [hr, hu_lt, hedge hu_adj.symm]
    · have hmid := (hint k (by omega) hk).2
      linarith only [hd, hmid]
  -- Every vertex except the first satisfies the lower bound with one edge.
  have hlower (k : ℕ) (hk0 : 0 < k) (hk : k < l.length) :
      r - T.dMax ≤ ‖T.pos l[k] - x‖ := by
    by_cases hnext : k + 1 < l.length
    · have hmid := (hint k hk0 hnext).1
      linarith only [hd, hmid]
    · have hlast : k = l.length - 1 := by omega
      subst k
      rcases hend with ⟨w, hw_eq | hw_adj, hw_ge⟩
      · rw [← hw_eq]
        linarith only [hr, hd, hw_ge]
      · linarith only [hr, hw_ge, hedge hw_adj]
  intro v hv
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  cases k with
  | zero =>
    have h₀ := hupper 0 (by omega)
    have h₁ := hlower 1 (by omega) (by omega)
    have hstep : ‖T.pos l[1] - x‖ ≤ T.dMax + ‖T.pos l[0] - x‖ :=
      hedge (hwalk 0 (by omega)).symm
    constructor
    · linarith only [h₁, hstep]
    · linarith only [h₀, hd]
  | succ k =>
    have hprev := hupper k hk
    have hcur := hlower k.succ (by omega) hk
    have hstep : ‖T.pos l[k.succ] - x‖ ≤ T.dMax + ‖T.pos l[k] - x‖ :=
      hedge (hwalk k hk).symm
    constructor
    · linarith only [hcur, hd]
    · linarith only [hprev, hstep]

/-- The arm flag is determined by the parent sample outside the frozen
child sample. -/
theorem arm_local {T : PeriodicTriangulation} (hc : VertexCovered T)
    (p q : Patch T) (hd : q.d = p.d) (hx : ‖q.x - p.x‖ ≤ p.R / 3)
    (hr : q.R ≤ p.R / 20) :
    DependsOnFinset (armFlag p q) (frozen p \ frozen q) := by
  have hp : 0 ≤ p.R := by
    linarith only [hx, norm_nonneg (q.x - p.x)]
  have hscale : 2 * q.R ≤ p.R / 2 := by
    linarith only [hr, hp]
  have hmem (v : T.V)
      (h : 2 * q.R - 2 * T.dMax ≤ ‖T.pos v - q.x‖ ∧
        ‖T.pos v - q.x‖ ≤ p.R / 2 + 2 * T.dMax) :
      v ∈ frozen p \ frozen q := by
    rw [Finset.mem_sdiff, frozen_mem hc p v, frozen_mem hc q v, not_le]
    constructor
    · have htri : ‖T.pos v - p.x‖ ≤ ‖T.pos v - q.x‖ + ‖q.x - p.x‖ := by
        simpa only [dist_eq_norm] using dist_triangle (T.pos v) q.x p.x
      linarith only [htri, h.2, hx, hp, p.edges, T.dMax_nonneg]
    · linarith only [h.1, q.size, hd, p.edges, T.dMax_pos]
  have hdir : ∀ (ω₁ ω₂ : T.V → Bool),
      (∀ v ∈ frozen p \ frozen q, ω₁ v = ω₂ v) →
      ω₁ ∈ armFlag p q → ω₂ ∈ armFlag p q := by
    rintro ω₁ ω₂ hE ⟨c, arms, shift, harms, hdisj, hang⟩
    refine ⟨c, arms, shift, ?_, hdisj, hang⟩
    intro i
    have hb := arm_vertex_bounds hscale (harms i)
    rcases harms i with ⟨hlen, hnodup, hwalk, hcol, hint, hstart, hend⟩
    refine ⟨hlen, hnodup, hwalk, ?_, hint, hstart, hend⟩
    intro v hv
    rw [← hE v (hmem v (hb v hv))]
    exact hcol v hv
  intro ω ω' hEq
  exact ⟨hdir ω ω' hEq, hdir ω' ω (fun v hv => (hEq v hv).symm)⟩

end
end FixedChart
