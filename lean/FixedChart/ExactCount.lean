-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import FixedChart.Defs
public import FixedChart.Excursions
public import FixedChart.Arcs
public import FixedChart.CutUnique
public import FixedChart.Escape
public import FixedChart.Trace

@[expose] public section

/-!
# Exact dependence and simultaneous excursion count for Lemma 4.1

The counting variable is indexed by the center and radius alone.
Its value is uniform over the declared edge bounds, weights, disks,
admissible extensions and finite families of distinct deep excursions.

Version 1.
-/

set_option autoImplicit false

open MeasureTheory BulkTransport PercolationRSW
open scoped Classical

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation}

/-- The full directed trace of a cut excursion, including its first
and last steps. -/
def Excursion.directedTrace {p : Patch T} {D : FixedChart.Disk p}
    {P : List T.V} (g : Excursion D P) : Set (T.V × T.V) :=
  {e | Count.UsesStep g.w.support e.1 e.2}

/-- The tagged triangles of a label determine all directed rim edges.
In particular, the starting vertex of the cyclic list is immaterial. -/
private theorem transfer_rim_edge {η : T.V → Bool}
    {l : T.Label} {c d : Bool} {P Q : List T.V}
    (hp : T.IsRimOfLabel η c l P) (hq : T.IsRimOfLabel η d l Q)
    {u v : T.V} (he : RingCount.OnEdge (T := T) P u v) :
    RingCount.OnEdge (T := T) Q u v := by
  obtain ⟨i, rfl, rfl⟩ := he
  obtain ⟨t, j, hx, hy, ht, hj, hl⟩ := hp.2.2.2.1 i
  rw [← hx, ← hy]
  exact (plane_edge hq t j).mp ⟨ht, hj, hl⟩

/-- A common directed step determines both the label and the entire
directed trace. The two rim lists may use different cyclic origins. -/
private theorem excursion_eq_of_step {p : Patch T}
    {D : FixedChart.Disk p} {η : T.V → Bool}
    {l k : T.Label} {c d : Bool} {P Q : List T.V}
    (hp : T.IsRimOfLabel η c l P) (hq : T.IsRimOfLabel η d k Q)
    (g : Excursion D P) (g' : Excursion D Q) {u v : T.V}
    (h : Count.UsesStep g.w.support u v)
    (h' : Count.UsesStep g'.w.support u v) :
    (l, g.directedTrace) = (k, g'.directedTrace) := by
  have hl : l = k :=
    RingCount.edge_unique hp hq (g.follows u v h) (g'.follows u v h')
  subst k
  -- Regard the second walk as a piece of the first rim list.
  let g₀ : Excursion D P :=
    { a := g'.a
      b := g'.b
      w := g'.w
      path := g'.path
      start := g'.start
      finish := g'.finish
      different := g'.different
      interior := g'.interior
      follows := fun x y hxy =>
        transfer_rim_edge hq hp (g'.follows x y hxy) }
  have hn : P.Nodup := hp.2.1.2.1
  have he : g.directedTrace = g'.directedTrace := by
    apply Set.ext
    intro e
    exact ⟨cut_unique hn g g₀ h h' e.1 e.2,
      cut_unique hn g₀ g h' h e.1 e.2⟩
  rw [he]

/-- A canonical patch for evaluating the counting variable. Its only
free geometric parameters are the center and radius. -/
private def countPatch (T : PeriodicTriangulation) (x : ℂ) (R : ℝ)
    (h : 100 * T.dMax ≤ R) : Patch T where
  d := T.dMax
  x := x
  R := R
  w := 0
  edges := le_rfl
  size := h
  inside := by simp

/-- Lemma 4.1. A single collar-dependent integer `N x R ω` bounds
every finite family of distinct deep cut excursions from exiting rims
in every admissible extension. Its exponential tail is uniform over
all sufficiently large radii and all centers.

Distinctness means injectivity of the pair consisting of the rim
label and the full directed trace. Several pieces of the same rim
are allowed, and the rim lists may be independently rotated.

The conclusion holds for every separating disk satisfying `Disk p`.
Neither of the three-arm exclusions is required. -/
theorem excursion_count (hc : VertexCovered T)
    (rsw : AllScalesRSWStatement T)
    (bk : ReimerInequality T PeriodicTriangulation.halfParam) :
    ∃ N : ℂ → ℝ → (T.V → Bool) → ℕ,
      (∀ (p : Patch T) (ω ξ : T.V → Bool),
        (∀ v, p.R/3 < ‖T.pos v - p.x‖ →
          ‖T.pos v - p.x‖ ≤ p.R + 3*p.d → ω v = ξ v) →
        N p.x p.R ω = N p.x p.R ξ) ∧
      (∀ (p : Patch T) (ω η : T.V → Bool), Extends p ω η →
        ∀ (D : FixedChart.Disk p) (ι : Type) [Finite ι]
          (lbl : ι → T.Label) (color : ι → Bool) (P : ι → List T.V)
          (g : ∀ i, Excursion D (P i)),
          (∀ i, T.IsRimOfLabel η (color i) (lbl i) (P i) ∧
            Exits p (P i)) →
          (∀ i, Deep (g i)) →
          Function.Injective (fun i => (lbl i, (g i).directedTrace)) →
          Nat.card ι ≤ N p.x p.R ω) ∧
      (∃ R₀ C c : ℝ, 0 < R₀ ∧ 0 < C ∧ 0 < c ∧
        ∀ (p : Patch T), R₀ ≤ p.R → ∀ n : ℕ,
          T.critMeasure.real {ω | n < N p.x p.R ω} ≤
            C * Real.exp (-c * (n : ℝ))) := by
  obtain ⟨B, hlocal, hwalk, R₀, C, c, hR₀, hC, hc', htail⟩ :=
    RingCount.exists_arc_bound hc rsw bk
  have hsize (p : Patch T) : 100 * T.dMax ≤ p.R := by
    linarith only [p.edges, p.size]
  let q (p : Patch T) : Patch T :=
    countPatch T p.x p.R (hsize p)
  let N (x : ℂ) (R : ℝ) : (T.V → Bool) → ℕ :=
    if h : 100 * T.dMax ≤ R then
      B (countPatch T x R h)
    else
      fun _ => 0
  have hN (p : Patch T) : N p.x p.R = B (q p) := by
    simp only [N, dite_eq_left (hsize p), q]
  -- Every original frozen disk contains the canonical frozen disk.
  have hle (p : Patch T) :
      (q p).R + 3*(q p).d ≤ p.R + 3*p.d := by
    change p.R + 3*T.dMax ≤ p.R + 3*p.d
    linarith only [p.edges]
  refine ⟨N, ?_, ?_, R₀, C, c, hR₀, hC, hc', ?_⟩
  · intro p ω ξ hagree
    rw [hN p]
    apply hlocal (q p) ω ξ
    intro v hi ho
    exact hagree v hi (ho.trans (hle p))
  · intro p ω η he D ι _ lbl color P g hrim hdeep hinj
    rw [hN p]
    have he' : Extends (q p) ω η :=
      ⟨he.1, fun v hv => he.2 v (hv.trans (hle p))⟩
    refine hwalk (q p) ω η he' ι color
      (fun i => (g i).a) (fun i => (g i).b) (fun i => (g i).w)
      ?_ ?_ ?_ ?_ ?_
    · -- Each walk inherits its rim color.
      intro i v hv
      exact (g i).mono (hrim i).1 hv
    · -- A deep visit lies strictly inside the inner ring radius.
      intro i
      obtain ⟨u, hu, hnear⟩ := hdeep i
      refine ⟨u, hu, ?_⟩
      change ‖T.pos u - p.x‖ < 35*p.R/100
      linarith only [hnear, RingCount.radius_pos p]
    · -- The initial boundary vertex supplies the outer visit.
      intro i
      exact ⟨(g i).a, SimpleGraph.Walk.start_mem_support (g i).w,
        D.beyond (g i).start⟩
    · -- The terminal boundary vertex is outside the ring as well.
      intro i hv
      have ho := ((RingCount.ring_mem hc (q p) (g i).b).mp hv).2
      exact (not_lt_of_ge ho) (D.beyond (g i).finish)
    · -- A shared directed step forces equality of excursion indices.
      intro i j u v hi hj
      apply hinj
      exact excursion_eq_of_step (hrim i).1 (hrim j).1 (g i) (g j) hi hj
  · intro p hp n
    rw [hN p]
    exact htail (q p) hp n

end
end FixedChart
