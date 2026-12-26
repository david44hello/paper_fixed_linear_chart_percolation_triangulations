-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Tripod
public import FixedChart.SplitPath

@[expose] public section

/-! # Double routes and avoidance of the closed core

The three-arm argument for the second assertion of (3.1).
Version 1.
-/

set_option autoImplicit false

open PercolationRSW SimpleGraph

namespace FixedChart
noncomputable section

/-- Split a simple monochromatic path at a distant vertex. Its two
ends supply two routes, and a third monochromatic walk supplies the
remaining route. Intersections are allowed near the center or at
distance at least `s`. -/
theorem double_route {T : PeriodicTriangulation} {p : Patch T} {D : FixedChart.Disk p}
    {ω η : T.V → Bool} (he : Extends p ω η) {a : T.V} (ha : a ∈ D.boundary)
    {u s : ℝ} (hu : 0 < u) (hus : 11*u*p.R < s) (hs : s ≤ p.R/4) (dsmall : p.d < u*p.R/100)
    {v z b x y : T.V} (q : T.G.Walk v z) (q3 : T.G.Walk x y) (c c3 : Bool)
    (hp : q.IsPath) (hb : b ∈ q.support) (hfar : s ≤ ‖T.pos b - T.pos a‖)
    (hbody : ∀ t ∈ q.support, t ∈ D.inside ∪ D.boundary)
    (hcolor : ∀ t ∈ q.support, η t = c)
    (hv : ‖T.pos v - T.pos a‖ ≤ 4*u*p.R) (hz : ‖T.pos z - T.pos a‖ ≤ 4*u*p.R)
    (hbody3 : ∀ t ∈ q3.support, t ∈ D.inside ∪ D.boundary)
    (hcolor3 : ∀ t ∈ q3.support, η t = c3)
    (hx : ‖T.pos x - T.pos a‖ ≤ 4*u*p.R) (hy : s ≤ ‖T.pos y - T.pos a‖)
    (hdis : ∀ t ∈ q.support, t ∈ q3.support → ‖T.pos t - T.pos a‖ ≤ 4*u*p.R ∨ s ≤ ‖T.pos t - T.pos a‖) :
    ω ∈ Collar.trimmed D (T.pos '' D.boundary) u s := by
  classical
  obtain ⟨_, _, hsub₁, hsub₂, hmeet⟩ := split_path hp hb
  refine three_routes (D := D) he ha hu hus hs dsmall
    (q.takeUntil b hb) (q.dropUntil b hb).reverse q3 c c c3
    (fun t ht => hbody t (hsub₁ ht))
    (fun t ht => hcolor t (hsub₁ ht)) hv hfar
    (fun t ht => hbody t (hsub₂ ht))
    (fun t ht => hcolor t (hsub₂ ht)) hz hfar
    hbody3 hcolor3 hx hy ?_
    (fun t ht => hdis t (hsub₁ ht))
    (fun t ht => hdis t (hsub₂ ht))
  intro t ht₁ ht₂
  right
  rw [hmeet t ht₁ ht₂]
  exact hfar

section Landing

variable {T : PeriodicTriangulation} {p : Patch T} {D : FixedChart.Disk p}
  {ω η : T.V → Bool} {δ h : ℝ} {a u z v : T.V} {c : Bool}

/-- A monochromatic path with both ends near a boundary vertex misses
the closed core whenever a monochromatic tail from its final vertex
reaches the core and meets the path only at that vertex. -/
theorem misses_core_of_tail (he : Extends p ω η) (ha : a ∈ D.boundary)
    (hgood : ω ∉ Collar.diskBad D (T.pos '' D.boundary) δ h) (hh : 0 < h) (hsmall : h < 1/1000)
    (dsmall : p.d < h*p.R/100)
    (q : T.G.Walk u z) (tail : T.G.Walk z v)
    (hp : q.IsPath)
    (hbody : ∀ t ∈ q.support, t ∈ D.inside ∪ D.boundary)
    (hcolor : ∀ t ∈ q.support, η t = c)
    (hu : ‖T.pos u - T.pos a‖ ≤ 2*h*p.R)
    (hz : ‖T.pos z - T.pos a‖ ≤ 2*h*p.R)
    (htail : tail.IsPath)
    (hbody' : ∀ t ∈ tail.support, t ∈ D.inside ∪ D.boundary)
    (hcolor' : ∀ t ∈ tail.support, η t = c)
    (hdis : ∀ t ∈ q.support, t ∈ tail.support → t = z)
    (hcore : ∃ y ∈ tail.support, ‖T.pos y - p.x‖ ≤ p.R/3) :
    ∀ t ∈ q.support, p.R/3 < ‖T.pos t - p.x‖ := by
  classical
  have hR : 0 < p.R := RingCount.radius_pos p
  have hsep : 11*h*p.R < p.R/4 := by
    calc
      11*h*p.R < (1/4)*p.R :=
        mul_lt_mul_of_pos_right (by linarith only [hsmall]) hR
      _ = p.R/4 := by ring
  have hnear : 2*h*p.R ≤ 4*h*p.R :=
    mul_le_mul_of_nonneg_right (by linarith only [hh]) hR.le
  have hfar (t : T.V) (ht : ‖T.pos t - p.x‖ ≤ p.R/3) :
      p.R/4 ≤ ‖T.pos t - T.pos a‖ := by
    have htri := dist_triangle (T.pos a) (T.pos t) p.x
    rw [dist_comm (T.pos a) (T.pos t)] at htri
    simp only [dist_eq_norm] at htri
    linarith only [D.beyond ha, htri, ht, hR]
  obtain ⟨y, hy, hycore⟩ := hcore
  obtain ⟨_, _, hsub, _, _⟩ := split_path htail hy
  intro b hb
  apply lt_of_not_ge
  intro hbcore
  have hfail : ω ∈ Collar.trimmed D (T.pos '' D.boundary) h (p.R/4) := by
    refine double_route (D := D) he ha hh hsep le_rfl dsmall
      (b := b) q (tail.takeUntil y hy) c c
      hp hb (hfar b hbcore) hbody hcolor
      (hu.trans hnear) (hz.trans hnear)
      (fun t ht => hbody' t (hsub ht))
      (fun t ht => hcolor' t (hsub ht))
      (hz.trans hnear) (hfar y hycore) ?_
    intro t ht ht'
    left
    rw [hdis t ht (hsub ht')]
    exact hz.trans hnear
  exact hgood (Or.inr hfail)

/-- The second assertion of (3.1) for a first contact `z` with a
piece `g`. Any simple monochromatic tail satisfying the stated
intersection and core conditions suffices. The boundary center `a`
can be used at either end of the piece. -/
theorem no_core_contact {P : List T.V} {g : Excursion D P}
    (he : Extends p ω η) (ha : a ∈ D.boundary)
    (hgood : ω ∉ Collar.diskBad D (T.pos '' D.boundary) δ h) (hh : 0 < h) (hsmall : h < 1/1000)
    (dsmall : p.d < h*p.R/100)
    (q : T.G.Walk u z) (tail : T.G.Walk z v)
    (hp : q.IsPath)
    (hbody : ∀ t ∈ q.support, t ∈ D.inside ∪ D.boundary)
    (hcolor : ∀ t ∈ q.support, η t = c)
    (hu : ‖T.pos u - T.pos a‖ ≤ 2*h*p.R)
    (hz : ‖T.pos z - T.pos a‖ ≤ 2*h*p.R)
    (_hzg : z ∈ g.w.support)
    (_hfirst : ∀ t ∈ q.support, t ∈ g.w.support → t = z)
    (htail : tail.IsPath)
    (hbody' : ∀ t ∈ tail.support, t ∈ D.inside ∪ D.boundary)
    (hcolor' : ∀ t ∈ tail.support, η t = c)
    (hdis : ∀ t ∈ q.support, t ∈ tail.support → t = z)
    (hcore : ∃ y ∈ tail.support, ‖T.pos y - p.x‖ ≤ p.R/3) :
    ∀ t ∈ q.support, p.R/3 < ‖T.pos t - p.x‖ :=
  misses_core_of_tail (D := D) he ha hgood hh hsmall dsmall
    q tail hp hbody hcolor hu hz htail hbody' hcolor' hdis hcore

end Landing

end
end FixedChart
