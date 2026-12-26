-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Exclude

@[expose] public section

/-! # Three routes with shared near and distant vertices
Version 1. -/

set_option autoImplicit false

open PercolationRSW SimpleGraph

namespace FixedChart
noncomputable section

/-- Three monochromatic walks witness collar failure if every shared
vertex lies in the closed inner disk or at distance at least `s`.
The walks may share their initial and final vertices. -/
theorem tripod_failure {T : PeriodicTriangulation} {p : Patch T}
    {D : FixedChart.Disk p} {ω η : T.V → Bool} (he : Extends p ω η)
    {a : T.V} (ha : a ∈ D.boundary) {u s : ℝ} (hu : 0 < u)
    (hus : 11*u*p.R < s) (hs : s ≤ p.R/4) (dsmall : p.d < u*p.R/100)
    {v z : Fin 3 → T.V} (w : ∀ i, T.G.Walk (v i) (z i)) (c : Fin 3 → Bool)
    (hinside : ∀ i, ∀ t ∈ (w i).support, t ∈ D.inside ∪ D.boundary)
    (hcol : ∀ i, ∀ t ∈ (w i).support, η t = c i)
    (hin : ∀ i, ‖T.pos (v i) - T.pos a‖ ≤ 4*u*p.R)
    (hout : ∀ i, s ≤ ‖T.pos (z i) - T.pos a‖)
    (hdis : ∀ i j, i ≠ j → ∀ t ∈ (w i).support, t ∈ (w j).support →
      ‖T.pos t - T.pos a‖ ≤ 4*u*p.R ∨ s ≤ ‖T.pos t - T.pos a‖) :
    ω ∈ Collar.trimmed D (T.pos '' D.boundary) u s := by
  classical
  have hur : 0 < u*p.R := mul_pos hu (RingCount.radius_pos p)
  have hgap : 4*u*p.R < s := by
    rw [mul_assoc 4 u p.R]
    rw [mul_assoc 11 u p.R] at hus
    linarith only [hur, hus]
  have hbound : 4*u*p.R + p.d ≤ 10*u*p.R := by
    rw [mul_assoc 4 u p.R, mul_assoc 10 u p.R]
    linarith only [hur, dsmall]
  choose b q l hsplit hb hq using fun i : Fin 3 =>
    tripod_suffix p a (4*u*p.R) (w i)
      ⟨v i, Walk.start_mem_support (w i), hin i⟩
      (hgap.trans_le (hout i))
  have hsub (i : Fin 3) (t : T.V) (ht : t ∈ (q i).support) :
      t ∈ (w i).support := by
    rw [hsplit i, Walk.mem_support_append_iff]
    exact Or.inr ht
  refine witness_failure (D := D) he ha hu hus hs dsmall
    (v := b) (z := z) q c
    (fun i t ht => hinside i t (hsub i t ht))
    (fun i t ht => hcol i t (hsub i t ht))
    (fun i => (hb i).trans hbound) hout ?_
  intro i j hij t hi hj
  exact (hdis i j hij t (hsub i t hi) (hsub j t hj)).resolve_left
    (not_le_of_gt (hq i t hi))

/-- A single route with its endpoints, color and crossing conditions. -/
private structure TripodRoute {T : PeriodicTriangulation} {p : Patch T}
    (D : FixedChart.Disk p) (η : T.V → Bool) (a : T.V) (u s : ℝ) where
  src : T.V
  dst : T.V
  walk : T.G.Walk src dst
  color : Bool
  inside : ∀ t ∈ walk.support, t ∈ D.inside ∪ D.boundary
  hcol : ∀ t ∈ walk.support, η t = color
  near : ‖T.pos src - T.pos a‖ ≤ 4*u*p.R
  far : s ≤ ‖T.pos dst - T.pos a‖

/-- Three individually specified routes give collar failure. Each pair
may meet anywhere in the closed inner disk or beyond the outer radius.
The three colors and the six endpoints are arbitrary. -/
theorem three_routes {T : PeriodicTriangulation} {p : Patch T}
    {D : FixedChart.Disk p} {ω η : T.V → Bool} (he : Extends p ω η)
    {a : T.V} (ha : a ∈ D.boundary) {u s : ℝ} (hu : 0 < u)
    (hus : 11*u*p.R < s) (hs : s ≤ p.R/4) (dsmall : p.d < u*p.R/100)
    {v1 z1 v2 z2 v3 z3 : T.V}
    (q1 : T.G.Walk v1 z1) (q2 : T.G.Walk v2 z2) (q3 : T.G.Walk v3 z3)
    (c1 c2 c3 : Bool)
    (hinside1 : ∀ t ∈ q1.support, t ∈ D.inside ∪ D.boundary)
    (hcol1 : ∀ t ∈ q1.support, η t = c1)
    (hin1 : ‖T.pos v1 - T.pos a‖ ≤ 4*u*p.R)
    (hout1 : s ≤ ‖T.pos z1 - T.pos a‖)
    (hinside2 : ∀ t ∈ q2.support, t ∈ D.inside ∪ D.boundary)
    (hcol2 : ∀ t ∈ q2.support, η t = c2)
    (hin2 : ‖T.pos v2 - T.pos a‖ ≤ 4*u*p.R)
    (hout2 : s ≤ ‖T.pos z2 - T.pos a‖)
    (hinside3 : ∀ t ∈ q3.support, t ∈ D.inside ∪ D.boundary)
    (hcol3 : ∀ t ∈ q3.support, η t = c3)
    (hin3 : ‖T.pos v3 - T.pos a‖ ≤ 4*u*p.R)
    (hout3 : s ≤ ‖T.pos z3 - T.pos a‖)
    (h12 : ∀ t ∈ q1.support, t ∈ q2.support →
      ‖T.pos t - T.pos a‖ ≤ 4*u*p.R ∨ s ≤ ‖T.pos t - T.pos a‖)
    (h13 : ∀ t ∈ q1.support, t ∈ q3.support →
      ‖T.pos t - T.pos a‖ ≤ 4*u*p.R ∨ s ≤ ‖T.pos t - T.pos a‖)
    (h23 : ∀ t ∈ q2.support, t ∈ q3.support →
      ‖T.pos t - T.pos a‖ ≤ 4*u*p.R ∨ s ≤ ‖T.pos t - T.pos a‖) :
    ω ∈ Collar.trimmed D (T.pos '' D.boundary) u s := by
  let r1 : TripodRoute D η a u s :=
    ⟨v1, z1, q1, c1, hinside1, hcol1, hin1, hout1⟩
  let r2 : TripodRoute D η a u s :=
    ⟨v2, z2, q2, c2, hinside2, hcol2, hin2, hout2⟩
  let r3 : TripodRoute D η a u s :=
    ⟨v3, z3, q3, c3, hinside3, hcol3, hin3, hout3⟩
  let r : Fin 3 → TripodRoute D η a u s := ![r1, r2, r3]
  refine tripod_failure (D := D) he ha hu hus hs dsmall
    (v := fun i => (r i).src) (z := fun i => (r i).dst)
    (fun i => (r i).walk) (fun i => (r i).color)
    (fun i => (r i).inside) (fun i => (r i).hcol)
    (fun i => (r i).near) (fun i => (r i).far) ?_
  intro i j
  fin_cases i <;> fin_cases j
  · exact fun hij => (hij rfl).elim
  · exact fun _ => h12
  · exact fun _ => h13
  · exact fun _ t hi hj => h12 t hj hi
  · exact fun hij => (hij rfl).elim
  · exact fun _ => h23
  · exact fun _ t hi hj => h13 t hj hi
  · exact fun _ t hi hj => h23 t hj hi
  · exact fun hij => (hij rfl).elim

end
end FixedChart
