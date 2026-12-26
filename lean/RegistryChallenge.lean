-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import Mathlib

/-! # The maximal rim inequality from plane graph and percolation inputs
Version 1. Theorem 2.1 of *Every Periodic Planar Triangulation Admits a Fixed
Linear Chart for Cardy's Formula in Fair Site Percolation*. The comparison appears at the end.
The definitions specify the plane, sphere, fields, laws and geometric hypotheses.
The other results of the paper are outside this comparison. The library
derives the chart and the triangular-reference limits from explicit inputs.
The identification of those three reference laws with continuum processes
is external.
-/
@[expose] public section
open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory ProbabilityTheory
namespace PercolationRSW
noncomputable def omega3 : ℂ :=
  ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

noncomputable def triSignedArea (v : Fin 3 → ℂ) : ℝ :=
  ((v 1 - v 0).re * (v 2 - v 0).im - (v 1 - v 0).im * (v 2 - v 0).re) / 2

noncomputable def triDiam (v : Fin 3 → ℂ) : ℝ :=
  max (‖v 1 - v 2‖) (max (‖v 2 - v 0‖) (‖v 0 - v 1‖))

noncomputable def triBarycenter (v : Fin 3 → ℂ) : ℂ :=
  (v 0 + v 1 + v 2) / 3

def clockwiseSide (v : Fin 3 → ℂ) (j : Fin 3) : ℂ :=
  v (j + 1) - v (j + 2)

noncomputable def pCoeff (v : Fin 3 → ℂ) : ℂ :=
  (1 / 3 : ℂ) * (clockwiseSide v 0 + clockwiseSide v 1 * starRingEnd ℂ omega3 +
    clockwiseSide v 2 * omega3)

noncomputable def qCoeff (v : Fin 3 → ℂ) : ℂ :=
  (1 / 3 : ℂ) * (clockwiseSide v 0 + clockwiseSide v 1 * omega3 +
    clockwiseSide v 2 * starRingEnd ℂ omega3)

def closedTriangle (v : Fin 3 → ℂ) : Set ℂ :=
  {z | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
    z = (a : ℂ) * v 0 + (b : ℂ) * v 1 + (c : ℂ) * v 2}

def openTriangle (v : Fin 3 → ℂ) : Set ℂ :=
  {z | ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧
    z = (a : ℂ) * v 0 + (b : ℂ) * v 1 + (c : ℂ) * v 2}

def closedSeg (z w : ℂ) : Set ℂ :=
  {p | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * w}

def openSeg (z w : ℂ) : Set ℂ :=
  {p | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p = ((1 - t : ℝ) : ℂ) * z + (t : ℂ) * w}

structure PeriodicTriangulation where
  V : Type
  [countableV : Countable V]
  [decEqV : DecidableEq V]
  G : SimpleGraph V
  pos : V → ℂ
  pos_injective : Function.Injective pos
  F : Type
  [countableF : Countable F]
  [decEqF : DecidableEq F]
  triVerts : F → Fin 3 → V
  tri_adj : ∀ (t : F) (i j : Fin 3), i ≠ j → G.Adj (triVerts t i) (triVerts t j)
  tri_pos_area : ∀ t : F, 0 < triSignedArea (fun j => pos (triVerts t j))
  openTri_disjoint : ∀ t u : F, t ≠ u →
    Disjoint (openTriangle (fun j => pos (triVerts t j)))
             (openTriangle (fun j => pos (triVerts u j)))
  closedTri_cover : ∀ z : ℂ, ∃ t : F, z ∈ closedTriangle (fun j => pos (triVerts t j))
  edges_planar : ∀ {u₁ v₁ u₂ v₂ : V}, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
    s(u₁, v₁) ≠ s(u₂, v₂) → Disjoint (openSeg (pos u₁) (pos v₁)) (openSeg (pos u₂) (pos v₂))
  edge_two_faces : ∀ {u v : V}, G.Adj u v →
    ∃! p : F × Fin 3, triVerts p.1 (p.2 + 1) = u ∧ triVerts p.1 (p.2 + 2) = v
  v₁ : ℂ
  v₂ : ℂ
  lattice_indep : v₁.re * v₂.im - v₁.im * v₂.re ≠ 0
  shiftV : ℤ × ℤ → V → V
  shiftV_zero : ∀ v : V, shiftV (0, 0) v = v
  shiftV_add : ∀ a b : ℤ × ℤ, ∀ v : V, shiftV (a + b) v = shiftV a (shiftV b v)
  shiftV_pos : ∀ a : ℤ × ℤ, ∀ v : V, pos (shiftV a v) = pos v + (a.1 : ℂ) * v₁ + (a.2 : ℂ) * v₂
  shiftV_adj : ∀ a : ℤ × ℤ, ∀ u v : V, G.Adj (shiftV a u) (shiftV a v) ↔ G.Adj u v
  shiftF : ℤ × ℤ → F → F
  shiftF_zero : ∀ t : F, shiftF (0, 0) t = t
  shiftF_add : ∀ a b : ℤ × ℤ, ∀ t : F, shiftF (a + b) t = shiftF a (shiftF b t)
  shiftF_verts : ∀ a : ℤ × ℤ, ∀ t : F, ∀ j : Fin 3,
    triVerts (shiftF a t) j = shiftV a (triVerts t j)
  fundFaces : Finset F
  fundFaces_nonempty : fundFaces.Nonempty
  fundFaces_tile : ∀ t : F, ∃! p : (ℤ × ℤ) × F, p.2 ∈ fundFaces ∧ shiftF p.1 p.2 = t

attribute [instance] PeriodicTriangulation.countableV PeriodicTriangulation.decEqV
  PeriodicTriangulation.countableF PeriodicTriangulation.decEqF
namespace PeriodicTriangulation
def triPos (T : PeriodicTriangulation) (t : F T) : Fin 3 → ℂ :=
  fun j => T.pos (T.triVerts t j)

noncomputable def barycenter (T : PeriodicTriangulation) (t : F T) : ℂ :=
  triBarycenter (T.triPos t)

noncomputable def dMax (T : PeriodicTriangulation) : ℝ :=
  T.fundFaces.sup' T.fundFaces_nonempty (fun t => triDiam (T.triPos t))

noncomputable def dLambda (T : PeriodicTriangulation) : ℝ :=
  ‖T.v₁‖ + ‖T.v₂‖

noncomputable def halfParam : unitInterval :=
  ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩

noncomputable def percMeasure (T : PeriodicTriangulation) (p : unitInterval) :
    Measure (T.V → Bool) :=
  Measure.infinitePi (fun (_ : T.V) => bernoulliMeasure true false p)

noncomputable def critMeasure (T : PeriodicTriangulation) : Measure (T.V → Bool) :=
  T.percMeasure halfParam
end PeriodicTriangulation

structure FiniteSphericalTriangulation where
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  [nonemptyV : Nonempty V]
  G : SimpleGraph V
  [decAdj : DecidableRel G.Adj]
  connectedG : G.Connected
  F : Type
  [fintypeF : Fintype F]
  [decEqF : DecidableEq F]
  [nonemptyF : Nonempty F]
  verts : F → Fin 3 → V
  verts_injective : ∀ t : F, Function.Injective (verts t)
  verts_adj : ∀ (t : F) (i j : Fin 3), i ≠ j → G.Adj (verts t i) (verts t j)
  oppSpoke : F × Fin 3 → F × Fin 3
  oppSpoke_invol : ∀ d : F × Fin 3, oppSpoke (oppSpoke d) = d
  oppSpoke_ne_face : ∀ d : F × Fin 3, (oppSpoke d).1 ≠ d.1
  oppSpoke_verts_1 : ∀ (t : F) (j : Fin 3),
    verts (oppSpoke (t, j)).1 ((oppSpoke (t, j)).2 + 1) = verts t (j + 2)
  oppSpoke_verts_2 : ∀ (t : F) (j : Fin 3),
    verts (oppSpoke (t, j)).1 ((oppSpoke (t, j)).2 + 2) = verts t (j + 1)
  spoke_injective : ∀ t : F, Function.Injective (fun j : Fin 3 => (oppSpoke (t, j)).1)
  edge_covered : ∀ {u v : V}, G.Adj u v →
    ∃ (t : F) (j : Fin 3), verts t (j + 1) = u ∧ verts t (j + 2) = v
  oriented_edge_unique : ∀ {t₁ t₂ : F} {j₁ j₂ : Fin 3},
    verts t₁ (j₁ + 1) = verts t₂ (j₂ + 1) → verts t₁ (j₁ + 2) = verts t₂ (j₂ + 2) →
    t₁ = t₂ ∧ j₁ = j₂
  dual_connected :
    (SimpleGraph.fromRel (fun t u : F => ∃ j : Fin 3, (oppSpoke (t, j)).1 = u)).Connected
  euler_sphere : Fintype.card V + Fintype.card F = G.edgeFinset.card + 2

attribute [instance] FiniteSphericalTriangulation.fintypeV
  FiniteSphericalTriangulation.decEqV FiniteSphericalTriangulation.nonemptyV
  FiniteSphericalTriangulation.decAdj FiniteSphericalTriangulation.fintypeF
  FiniteSphericalTriangulation.decEqF FiniteSphericalTriangulation.nonemptyF
namespace FiniteSphericalTriangulation
def dualGraph (T : FiniteSphericalTriangulation) : SimpleGraph T.F where
  Adj t u := ∃ j : Fin 3, (T.oppSpoke (t, j)).1 = u
  symm := ⟨fun t u h => by
    rcases h with ⟨j, rfl⟩
    refine ⟨(T.oppSpoke (t, j)).2, ?_⟩
    exact congrArg Prod.fst (T.oppSpoke_invol (t, j))⟩
  loopless := ⟨fun t h => by
    rcases h with ⟨j, hj⟩
    exact T.oppSpoke_ne_face (t, j) hj⟩

instance instDecidableRelDualGraph (T : FiniteSphericalTriangulation) :
    DecidableRel T.dualGraph.Adj :=
  fun t u => decidable_of_iff (∃ j : Fin 3, (T.oppSpoke (t, j)).1 = u) Iff.rfl

def dualEdgeOfSpoke (T : FiniteSphericalTriangulation) (d : T.F × Fin 3) : Sym2 T.F :=
  s(d.1, (T.oppSpoke d).1)

def occupiedDualEdges (T : FiniteSphericalTriangulation) (ω : T.V → Bool) :
    Finset (Sym2 T.F) :=
  T.dualGraph.edgeFinset.filter (fun e =>
    ∃ d : T.F × Fin 3, T.dualEdgeOfSpoke d = e ∧
      ω (T.verts d.1 (d.2 + 1)) ≠ ω (T.verts d.1 (d.2 + 2)))

def IsSimpleDualCircuit (T : FiniteSphericalTriangulation) (L : Finset (Sym2 T.F)) : Prop :=
  L ⊆ T.dualGraph.edgeFinset ∧ L.Nonempty ∧
    (∀ t : T.F,
      let deg := (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (t, j) ∈ L)).card
      deg = 0 ∨ deg = 2) ∧
    ∀ t u : T.F,
      (∃ j : Fin 3, T.dualEdgeOfSpoke (t, j) ∈ L) →
      (∃ k : Fin 3, T.dualEdgeOfSpoke (u, k) ∈ L) →
      (SimpleGraph.fromEdgeSet (L : Set (Sym2 T.F))).Reachable t u

def vertexOnDualSet (T : FiniteSphericalTriangulation) (L : Finset (Sym2 T.F)) (t : T.F) : Prop :=
  ∃ j : Fin 3, T.dualEdgeOfSpoke (t, j) ∈ L

def spokeInSameComp (T : FiniteSphericalTriangulation) (L : Finset (Sym2 T.F))
    (d₁ d₂ : T.F × Fin 3) : Prop :=
  T.dualEdgeOfSpoke d₁ ∉ L ∧ T.dualEdgeOfSpoke d₂ ∉ L ∧
    (T.dualEdgeOfSpoke d₁ = T.dualEdgeOfSpoke d₂ ∨
      ∃ (u₁ u₂ : T.F) (hu₁ : ¬ T.vertexOnDualSet L u₁) (hu₂ : ¬ T.vertexOnDualSet L u₂),
        (u₁ = d₁.1 ∨ u₁ = (T.oppSpoke d₁).1) ∧
        (u₂ = d₂.1 ∨ u₂ = (T.oppSpoke d₂).1) ∧
        (T.dualGraph.induce {v : T.F | ¬ T.vertexOnDualSet L v}).Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩)

noncomputable def labelsOf (T : FiniteSphericalTriangulation) (ω : T.V → Bool) :
    Finset (Finset (Sym2 T.F) × Finset (T.F × Fin 3)) := by
  classical
  let circuits := Finset.univ.filter (fun L : Finset (Sym2 T.F) =>
    T.IsSimpleDualCircuit L ∧ L ⊆ T.occupiedDualEdges ω)
  exact circuits.biUnion fun L =>
    (Finset.univ.filter (fun d : T.F × Fin 3 => T.dualEdgeOfSpoke d ∉ L)).image fun d =>
      (L, Finset.univ.filter (fun d' => T.spokeInSameComp L d d'))
end FiniteSphericalTriangulation

/- Crossing events and finite witnesses for disjoint occurrence. -/

noncomputable def rotatedRect (θ : ℝ) (x : ℂ) (a b : ℝ) : Set ℂ :=
  {z | let w := Complex.exp (-(θ * Complex.I)) * (z - x)
       |w.re| ≤ a / 2 ∧ |w.im| ≤ b / 2}

noncomputable def rectLeftSide (θ : ℝ) (x : ℂ) (a b : ℝ) : Set ℂ :=
  {z | let w := Complex.exp (-(θ * Complex.I)) * (z - x)
       w.re = -(a / 2) ∧ |w.im| ≤ b / 2}

noncomputable def rectRightSide (θ : ℝ) (x : ℂ) (a b : ℝ) : Set ℂ :=
  {z | let w := Complex.exp (-(θ * Complex.I)) * (z - x)
       w.re = a / 2 ∧ |w.im| ≤ b / 2}

noncomputable def rectBottomSide (θ : ℝ) (x : ℂ) (a b : ℝ) : Set ℂ :=
  {z | let w := Complex.exp (-(θ * Complex.I)) * (z - x)
       |w.re| ≤ a / 2 ∧ w.im = -(b / 2)}

noncomputable def rectTopSide (θ : ℝ) (x : ℂ) (a b : ℝ) : Set ℂ :=
  {z | let w := Complex.exp (-(θ * Complex.I)) * (z - x)
       |w.re| ≤ a / 2 ∧ w.im = b / 2}

def IsVertexWalk {V : Type*} (G : SimpleGraph V) (l : List V) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < l.length), G.Adj (getElem l i (Nat.lt_of_succ_lt hi)) (getElem l (i+1) hi)

def HasColorCrossing (T : PeriodicTriangulation) (c : Bool) (R S₁ S₂ : Set ℂ)
    (ω : T.V → Bool) : Prop :=
  ∃ (l : List T.V) (hlen : 2 ≤ l.length),
    IsVertexWalk T.G l ∧
    (∀ v ∈ l, ω v = c) ∧
    (∀ (i : ℕ) (h0 : 0 < i) (hi : i + 1 < l.length), T.pos (getElem l i (Nat.lt_of_succ_lt hi)) ∈ R) ∧
    (∃ z ∈ closedSeg (T.pos (l[0]'(Nat.lt_of_succ_le (Nat.le_trans (by decide : 1 ≤ 2) hlen)))) (T.pos (l[1]'(Nat.lt_of_succ_le hlen))), z ∈ S₁) ∧
    (∃ z ∈ closedSeg (T.pos (l[l.length - 2]'(Nat.sub_lt (lt_of_lt_of_le (by decide : 0 < 2) hlen) (by decide)))) (T.pos (l[l.length - 1]'(Nat.sub_lt (lt_of_lt_of_le (by decide : 0 < 2) hlen) (by decide)))),
      z ∈ S₂)

noncomputable def horizBlackCross (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) (a b : ℝ) :
    Set (T.V → Bool) :=
  {ω | HasColorCrossing T true (rotatedRect θ x a b)
        (rectLeftSide θ x a b) (rectRightSide θ x a b) ω}

noncomputable def horizWhiteCross (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) (a b : ℝ) :
    Set (T.V → Bool) :=
  {ω | HasColorCrossing T false (rotatedRect θ x a b)
        (rectLeftSide θ x a b) (rectRightSide θ x a b) ω}

noncomputable def vertBlackCross (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) (a b : ℝ) :
    Set (T.V → Bool) :=
  {ω | HasColorCrossing T true (rotatedRect θ x a b)
        (rectBottomSide θ x a b) (rectTopSide θ x a b) ω}

noncomputable def vertWhiteCross (T : PeriodicTriangulation) (θ : ℝ) (x : ℂ) (a b : ℝ) :
    Set (T.V → Bool) :=
  {ω | HasColorCrossing T false (rotatedRect θ x a b)
        (rectBottomSide θ x a b) (rectTopSide θ x a b) ω}

def openDisk (x : ℂ) (r : ℝ) : Set ℂ :=
  {z | ‖z - x‖ < r}

def AnnulusCircuitEvent (T : PeriodicTriangulation) (c : Bool) (x : ℂ) (r R : ℝ) :
    Set (T.V → Bool) :=
  {ω | ∃ (cyc : List T.V) (hlen : 3 ≤ cyc.length), cyc.Nodup ∧
    (∀ i : Fin cyc.length,
      T.G.Adj ((getElem cyc i.val i.isLt)) (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt i.isLt)))) ∧
    (∀ v ∈ cyc, ω v = c ∧ r ≤ ‖T.pos v - x‖ ∧ ‖T.pos v - x‖ < R) ∧
    (∀ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) → γ 0 ∈ openDisk x r → γ 1 ∉ openDisk x R →
      ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ i : Fin cyc.length,
        γ t ∈ closedSeg (T.pos ((getElem cyc i.val i.isLt)))
          (T.pos (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt i.isLt)))))}

def word3BWB : Fin 3 → Bool := ![true, false, true]

def disjointOccur {V : Type*} (A B : Set (V → Bool)) : Set (V → Bool) :=
  {ω | ∃ K L : Finset V, Disjoint K L ∧
    (∀ ω' : V → Bool, (∀ v ∈ K, ω' v = ω v) → ω' ∈ A) ∧
    (∀ ω' : V → Bool, (∀ v ∈ L, ω' v = ω v) → ω' ∈ B)}

def DependsOnFinset {V : Type*} (A : Set (V → Bool)) (S : Finset V) : Prop :=
  ∀ ω ω' : V → Bool, (∀ v ∈ S, ω v = ω' v) → (ω ∈ A ↔ ω' ∈ A)

namespace PeriodicTriangulation
noncomputable def oppSpoke (T : PeriodicTriangulation) (d : T.F × Fin 3) : T.F × Fin 3 :=
  Classical.choose (T.edge_two_faces (T.tri_adj d.1 (d.2 + 2) (d.2 + 1) ((by decide : ∀ k : Fin 3, k + 2 ≠ k + 1) d.2)))

noncomputable def dualEdgeOfSpoke (T : PeriodicTriangulation) (d : T.F × Fin 3) : Sym2 T.F :=
  s(d.1, (T.oppSpoke d).1)

def dualGraph (T : PeriodicTriangulation) : SimpleGraph T.F where
  Adj t u := ∃ j : Fin 3, (T.oppSpoke (t, j)).1 = u
  symm := ⟨fun t u ⟨j, hj⟩ => by
    have hspec := Classical.choose_spec
      (T.edge_two_faces (T.tri_adj t (j + 2) (j + 1) ((by decide : ∀ k : Fin 3, k + 2 ≠ k + 1) j)))
    set d' : T.F × Fin 3 := T.oppSpoke (t, j)
    have h1 : T.triVerts d'.1 (d'.2 + 1) = T.triVerts t (j + 2) := hspec.1.1
    have h2 : T.triVerts d'.1 (d'.2 + 2) = T.triVerts t (j + 1) := hspec.1.2
    refine ⟨d'.2, ?_⟩
    have hspec2 := Classical.choose_spec
      (T.edge_two_faces (T.tri_adj d'.1 (d'.2 + 2) (d'.2 + 1) ((by decide : ∀ k : Fin 3, k + 2 ≠ k + 1) d'.2)))
    have heq : T.oppSpoke (d'.1, d'.2) = (t, j) := (hspec2.2 (t, j) ⟨h2.symm, h1.symm⟩).symm
    have hfst : (T.oppSpoke (d'.1, d'.2)).1 = t := congrArg Prod.fst heq
    rw [← hj]
    exact hfst⟩
  loopless := ⟨fun t ⟨j, hj⟩ => by
    have hspec := (Classical.choose_spec
      (T.edge_two_faces (T.tri_adj t (j + 2) (j + 1) ((by decide : ∀ k : Fin 3, k + 2 ≠ k + 1) j)))).1
    set d' : T.F × Fin 3 := T.oppSpoke (t, j)
    have h1 : T.triVerts d'.1 (d'.2 + 1) = T.triVerts t (j + 2) := hspec.1
    have h2 : T.triVerts d'.1 (d'.2 + 2) = T.triVerts t (j + 1) := hspec.2
    have h1' : T.triVerts t (d'.2 + 1) = T.triVerts t (j + 2) := by
      simpa [d', hj] using h1
    have h2' : T.triVerts t (d'.2 + 2) = T.triVerts t (j + 1) := by
      simpa [d', hj] using h2
    have hinj : Function.Injective (T.triVerts t) := fun a b hab => by
      by_contra hne'
      exact (T.tri_adj t a b hne').ne hab
    exact (by decide : ∀ a b : Fin 3, a + 1 = b + 2 → a + 2 = b + 1 → False) d'.2 j (hinj h1') (hinj h2')⟩

noncomputable def occupiedDualEdges (T : PeriodicTriangulation) (ω : T.V → Bool) :
    Set (Sym2 T.F) :=
  {e | ∃ d : T.F × Fin 3, T.dualEdgeOfSpoke d = e ∧
    ω (T.triVerts d.1 (d.2 + 1)) ≠ ω (T.triVerts d.1 (d.2 + 2))}

def IsSimpleFiniteDualCircuit (T : PeriodicTriangulation) (L : Finset (Sym2 T.F)) : Prop :=
  L.Nonempty ∧
    (∀ e ∈ L, ∃ d : T.F × Fin 3, T.dualEdgeOfSpoke d = e) ∧
    (∀ t : T.F,
      let deg := (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (t, j) ∈ L)).card
      deg = 0 ∨ deg = 2) ∧
    ∀ t u : T.F,
      (∃ j : Fin 3, T.dualEdgeOfSpoke (t, j) ∈ L) →
      (∃ k : Fin 3, T.dualEdgeOfSpoke (u, k) ∈ L) →
      (SimpleGraph.fromEdgeSet (L : Set (Sym2 T.F))).Reachable t u

def vertexOnDualSet (T : PeriodicTriangulation) (L : Finset (Sym2 T.F)) (t : T.F) : Prop :=
  ∃ j : Fin 3, T.dualEdgeOfSpoke (t, j) ∈ L

def spokeInSameComp (T : PeriodicTriangulation) (L : Finset (Sym2 T.F))
    (d₁ d₂ : T.F × Fin 3) : Prop :=
  T.dualEdgeOfSpoke d₁ ∉ L ∧ T.dualEdgeOfSpoke d₂ ∉ L ∧
    (T.dualEdgeOfSpoke d₁ = T.dualEdgeOfSpoke d₂ ∨
      ∃ (u₁ u₂ : T.F) (hu₁ : ¬ T.vertexOnDualSet L u₁) (hu₂ : ¬ T.vertexOnDualSet L u₂),
        (u₁ = d₁.1 ∨ u₁ = (T.oppSpoke d₁).1) ∧
        (u₂ = d₂.1 ∨ u₂ = (T.oppSpoke d₂).1) ∧
        (T.dualGraph.induce {v : T.F | ¬ T.vertexOnDualSet L v}).Reachable ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩)

abbrev Label (T : PeriodicTriangulation) := Finset (Sym2 T.F) × Set (T.F × Fin 3)

def IsActiveLabel (T : PeriodicTriangulation) (ω : T.V → Bool) (lam : T.Label) : Prop :=
  T.IsSimpleFiniteDualCircuit lam.1 ∧
    (∀ e ∈ lam.1, e ∈ T.occupiedDualEdges ω) ∧
    ∃ d : T.F × Fin 3, T.dualEdgeOfSpoke d ∉ lam.1 ∧
      lam.2 = {d' | T.spokeInSameComp lam.1 d d'}

noncomputable def Zval (T : PeriodicTriangulation) (ω : T.V → Bool) (lam : T.Label) (t : T.F) : ℂ := by
  classical
  exact ∑ j : Fin 3, omega3 ^ (j.val : ℕ) *
    (if T.IsActiveLabel ω lam ∧ T.dualEdgeOfSpoke (t, j) ∉ lam.1 ∧ (t, j) ∈ lam.2
     then (1 : ℂ) else 0)

def taggedFaces (T : PeriodicTriangulation) (lam : T.Label) : Set T.F :=
  {t | T.vertexOnDualSet lam.1 t ∧ ∃ j : Fin 3, T.dualEdgeOfSpoke (t, j) ∉ lam.1 ∧ (t, j) ∈ lam.2}

noncomputable def UfieldInf (T : PeriodicTriangulation) (g : T.F → ℂ) (ω : T.V → Bool)
    (lam : T.Label) : ℂ :=
  ∑' t : T.F, g t * pCoeff (T.triPos t) * T.Zval ω lam t

noncomputable def QfieldInf (T : PeriodicTriangulation) (g : T.F → ℂ) (ω : T.V → Bool)
    (lam : T.Label) : ℂ :=
  ∑' t : T.F, g t * qCoeff (T.triPos t) * starRingEnd ℂ (T.Zval ω lam t)

noncomputable def VfieldInf (T : PeriodicTriangulation) (g : T.F → ℂ) (ω : T.V → Bool)
    (lam : T.Label) : ℂ :=
  T.UfieldInf g ω lam + T.QfieldInf g ω lam

def IsSimplePrimalCycle (T : PeriodicTriangulation) (cyc : List T.V) : Prop :=
  3 ≤ cyc.length ∧ cyc.Nodup ∧
    ∀ i : Fin cyc.length,
      T.G.Adj cyc[i.val] (cyc[(i.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))

def IsRimOfLabel (T : PeriodicTriangulation) (ω : T.V → Bool) (c : Bool)
    (lam : T.Label) (P : List T.V) : Prop :=
  T.IsActiveLabel ω lam ∧ T.IsSimplePrimalCycle P ∧ (∀ v ∈ P, ω v = c) ∧
    (∀ i : Fin P.length,
      ∃ (t : T.F) (j : Fin 3),
        T.triVerts t (j + 2) = P[i.val] ∧
        T.triVerts t (j + 1) = P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)) ∧
        T.vertexOnDualSet lam.1 t ∧ T.dualEdgeOfSpoke (t, j) ∉ lam.1 ∧ (t, j) ∈ lam.2) ∧
    (∀ t ∈ T.taggedFaces lam,
      ∃ (i : Fin P.length) (j : Fin 3),
        T.triVerts t (j + 2) = P[i.val] ∧
        T.triVerts t (j + 1) = P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)))
end PeriodicTriangulation

def ReimerInequality (T : PeriodicTriangulation) (p : unitInterval) : Prop :=
  ∀ A B : Set (T.V → Bool), ∀ S : Finset T.V,
    DependsOnFinset A S → DependsOnFinset B S →
    (T.percMeasure p).real (disjointOccur A B) ≤
      (T.percMeasure p).real A * (T.percMeasure p).real B
section
variable {V : Type*} [DecidableEq V]
def extendFalse (S : Finset V) (f : S → Bool) : V → Bool :=
  fun w => if hw : w ∈ S then f ⟨w, hw⟩ else false
end

noncomputable def PeriodicTriangulation.ballVertsFinset (T : PeriodicTriangulation)
    (x : ℂ) (M : ℝ) : Finset T.V := by
  classical
  let R₀ : ℝ := T.fundFaces.sup' T.fundFaces_nonempty
    (fun t => max (‖T.pos (T.triVerts t 0)‖)
                  (max (‖T.pos (T.triVerts t 1)‖) (‖T.pos (T.triVerts t 2)‖)))
  let B : ℝ := max M 0 + ‖x‖ + R₀
  let det := |T.v₁.re * T.v₂.im - T.v₁.im * T.v₂.re|
  let Mv := |T.v₁.re| + |T.v₁.im| + |T.v₂.re| + |T.v₂.im|
  let K : ℤ := Int.ceil (B * Mv / det)
  let box : Finset (ℤ × ℤ) := Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K
  let allV : Finset T.V :=
    box.biUnion fun a => T.fundFaces.biUnion fun t₀ =>
      (Finset.univ : Finset (Fin 3)).image fun j => T.shiftV a (T.triVerts t₀ j)
  exact allV.filter (fun v => ‖T.pos v - x‖ ≤ M)
open scoped Classical
/- Companion I, the all-scales box and annulus bounds. -/

def AllScalesRSWStatement (T : PeriodicTriangulation) : Prop :=
  ∃ (cRSW r₀ : ℝ → ℝ) (c_circ : ℝ),
    (∀ ρ : ℝ, 0 < ρ → 0 < cRSW ρ ∧ cRSW ρ ≤ 1 / 2) ∧
    (∀ ρ : ℝ, 0 < ρ → 10 * (T.dMax + T.dLambda) ≤ r₀ ρ) ∧
    (∀ (ρ θ r : ℝ) (x : ℂ), 0 < ρ → r₀ ρ ≤ r →
      cRSW ρ ≤ (T.critMeasure).real (horizBlackCross T θ x (ρ * r) r) ∧
      (T.critMeasure).real (horizBlackCross T θ x (ρ * r) r) ≤ 1 - cRSW (1 / ρ) ∧
      cRSW ρ ≤ (T.critMeasure).real (horizWhiteCross T θ x (ρ * r) r) ∧
      (T.critMeasure).real (horizWhiteCross T θ x (ρ * r) r) ≤ 1 - cRSW (1 / ρ) ∧
      cRSW ρ ≤ (T.critMeasure).real (vertBlackCross T θ x r (ρ * r)) ∧
      (T.critMeasure).real (vertBlackCross T θ x r (ρ * r)) ≤ 1 - cRSW (1 / ρ) ∧
      cRSW ρ ≤ (T.critMeasure).real (vertWhiteCross T θ x r (ρ * r)) ∧
      (T.critMeasure).real (vertWhiteCross T θ x r (ρ * r)) ≤ 1 - cRSW (1 / ρ)) ∧
    0 < c_circ ∧ c_circ < 1 ∧
    ∀ (b : Bool) (x : ℂ) (r : ℝ), 3 * r₀ 7 ≤ r →
      c_circ ≤ (T.critMeasure).real (AnnulusCircuitEvent T b x r (2 * r))
end PercolationRSW
open PercolationRSW Filter
noncomputable section
namespace BulkTransport
abbrev SphereLabel (S : FiniteSphericalTriangulation) :=
  Finset (Sym2 S.F) × Finset (S.F × Fin 3)

def taggedEdge (S : FiniteSphericalTriangulation) (l : SphereLabel S) (u v : S.V) : Prop :=
  ∃ (t : S.F) (j : Fin 3), S.vertexOnDualSet l.1 t ∧
    S.dualEdgeOfSpoke (t,j) ∉ l.1 ∧ (t,j) ∈ l.2 ∧
    S.verts t (j + 2) = u ∧ S.verts t (j + 1) = v

def VertexCovered (T : PeriodicTriangulation) : Prop :=
  ∀ v : T.V, ∃ (t : T.F) (j : Fin 3), T.triVerts t j = v
end BulkTransport
open BulkTransport
namespace FixedChart
open scoped Classical
/- Weighted rim sums. The final clause on WholeMaximum relates the finite sums
to the complete sum over exiting rims. -/
variable (T : PeriodicTriangulation)
def FiniteClusters (ω : T.V → Bool) : Prop :=
  ∀ v, {u | ∃ p : T.G.Walk v u, ∀ z ∈ p.support, ω z = ω v}.Finite

structure Patch where
  d : ℝ
  x : ℂ
  R : ℝ
  w : T.F →₀ ℂ
  edges : T.dMax ≤ d
  size : 100 * d ≤ R
  inside : ∀ t ∈ w.support, ‖T.barycenter t - x‖ < R / 5
variable {T}
def budget (p : Patch T) : ℝ := ∑ t ∈ p.w.support, ‖p.w t‖ ^ 2

def weighted (w : T.F →₀ ℂ) (ω : T.V → Bool) (l : T.Label) : ℂ :=
  ∑ t ∈ w.support, w t * conj (T.Zval ω l t)

def Extends (p : Patch T) (ω η : T.V → Bool) : Prop :=
  FiniteClusters T η ∧ ∀ v, ‖T.pos v - p.x‖ ≤ p.R + 3*p.d → η v = ω v

def Leaves (p : Patch T) (η : T.V → Bool) (l : T.Label) : Prop :=
  ∃ c P, T.IsRimOfLabel η c l P ∧ ∃ v ∈ P, 2*p.R < ‖T.pos v - p.x‖

def energies (p : Patch T) (ω : T.V → Bool) : Set ℝ :=
  {v | ∃ η, Extends p ω η ∧ ∃ s : Finset T.Label, (∀ l ∈ s, Leaves p η l) ∧
    v = ∑ l ∈ s, ‖weighted (T := T) p.w η l‖ ^ 2}

def localMax (p : Patch T) (ω : T.V → Bool) : ℝ := Real.sqrt (sSup (energies p ω))

def Maximal (T : PeriodicTriangulation) : Prop :=
  ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 < C ∧ ∀ p : Patch T,
    (∀ ω, (localMax p ω)^2 ∈ energies p ω) ∧
    Integrable (fun ω => localMax p ω ^ q) T.critMeasure ∧
    (∫ ω, localMax p ω ^ q ∂T.critMeasure) ^ (1 / q) ≤ C * Real.sqrt (budget p)

def rimEnergy (p : Patch T) (η : T.V → Bool) (l : T.Label) : ℝ :=
  if Leaves p η l then ‖weighted (T := T) p.w η l‖^2 else 0

def WholeMaximum (p : Patch T) (ω : T.V → Bool) : Prop :=
  (∀ η, (Function.support (rimEnergy p η)).Finite) ∧
  IsGreatest {v : ℝ | ∃ η, Extends p ω η ∧ v = ∑' l, rimEnergy p η l} (localMax p ω ^ 2)

namespace Count
variable {W : Type*}
def UsesStep (L : List W) (x y : W) : Prop :=
  ∃ l r : List W, L = l ++ (x :: y :: r)
end Count
open _root_.FixedChart.Count SimpleGraph
/- Finite clipped rectangle with a fresh vertex at each cut. -/
namespace Collar
section
variable (T : PeriodicTriangulation)
def positive (n : ℂ) (v : T.V) : Prop := 0 < inner ℝ n (T.pos v)

def dips (r : ℝ) (u v : T.V) : Prop :=
  ∃ z ∈ closedSeg (T.pos u) (T.pos v), ‖z‖ < r

abbrev Port := Bool × T.V × T.V
variable {T}
def abscissa (n z : ℂ) := inner ℝ (n * Complex.I) z

structure Arm (T : PeriodicTriangulation) (n : ℂ) (r s : ℝ) where
  a : T.V
  b : T.V
  path : T.G.Walk a b
  near : ‖T.pos a‖ < r
  inside : ∀ v ∈ path.support, positive T n v ∧ ‖T.pos v‖ < s ∧ (v = a ∨ r ≤ ‖T.pos v‖)
  right : T.V
  leave : T.G.Adj b right ∧ positive T n right ∧ s < ‖T.pos right‖
  contact : ℂ
  contact_mem : contact ∈ openSeg (T.pos b) (T.pos right)
  contact_norm : ‖contact‖ = s
end

def simpleAlternating (T : PeriodicTriangulation) (n : ℂ) (r s : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ w : Fin 3 → Arm T n r s, (∀ i, (w i).path.IsPath) ∧
    Pairwise (fun i j => Disjoint {v | v ∈ (w i).path.support} {v | v ∈ (w j).path.support}) ∧
    StrictMono (fun i => abscissa n (w i).contact) ∧
    ∀ i, ∀ v ∈ (w i).path.support, ω v = word3BWB i}

def AlternatingSimpleBound (T : PeriodicTriangulation) : Prop :=
  ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ ∀ n : ℂ, ‖n‖ = 1 →
    ∀ r s : ℝ, L ≤ r → r + 2*T.dMax < s →
      T.critMeasure.real (simpleAlternating T n r s) ≤ C * (r/s)^2

def keep (T : PeriodicTriangulation) (s : ℝ) := T.ballVertsFinset 0 (s + T.dMax)

def ports (T : PeriodicTriangulation) (s : ℝ) : Finset (Port T) :=
  Finset.univ ×ˢ (keep T s ×ˢ keep T s)

abbrev Samples (T : PeriodicTriangulation) (s : ℝ) :=
  (↥(keep T s) → Bool) × (↥(ports T s) → Bool)

def paint (T : PeriodicTriangulation) (s : ℝ) (ω : Samples T s) :=
  (extendFalse (keep T s) ω.1, extendFalse (ports T s) ω.2)

def fair (I : Type) [Fintype I] : Measure (I → Bool) :=
  Measure.pi (fun _ : I => bernoulliMeasure true false PeriodicTriangulation.halfParam)

def coinLaw (T : PeriodicTriangulation) (s : ℝ) : Measure (Samples T s) :=
  (fair ↥(keep T s)).prod (fair ↥(ports T s))

def line (x y : ℂ) (t : ℝ) := ((1-t : ℝ) : ℂ)*x + (t:ℂ)*y

structure Stop (x y : ℂ) (r s : ℝ) (b : Bool) where
  t : ℝ
  start : 0 < t
  stop : t < 1
  radius : ‖line x y t‖ = if b then s else r
  before : ∀ u ∈ Set.Ico (0:ℝ) t, r < ‖line x y u‖ ∧ ‖line x y u‖ < s
section
variable (T : PeriodicTriangulation) (n : ℂ) (r s : ℝ)
def retained (v : T.V) : Prop :=
  positive T n v ∧ r < ‖T.pos v‖ ∧ ‖T.pos v‖ < s

def coreEdge (u v : T.V) : Prop :=
  T.G.Adj u v ∧ retained T n r s u ∧ retained T n r s v ∧ ¬ dips T r u v

def validPort (e : Port T) : Prop :=
  retained T n r s e.2.1 ∧ T.G.Adj e.2.1 e.2.2 ∧ positive T n e.2.2 ∧
    if e.1 then s < ‖T.pos e.2.2‖ else dips T r e.2.1 e.2.2

abbrev EndPoint := {e : Port T // validPort T n r s e}

abbrev Cuts := ∀ e : EndPoint T n r s,
    Stop (T.pos e.val.2.1) (T.pos e.val.2.2) r s e.val.1
variable {T n r s}
def stub (e : EndPoint T n r s) (f : Cuts T n r s) : Set ℂ :=
  {z | ∃ t ∈ Set.Ioc (0:ℝ) (f e).t, line (T.pos e.val.2.1) (T.pos e.val.2.2) t = z}

def foot (e : EndPoint T n r s) (f : Cuts T n r s) : ℂ :=
  line (T.pos e.val.2.1) (T.pos e.val.2.2) (f e).t

def inRect (n : ℂ) (r s : ℝ) (z : ℂ) : Prop :=
  0 < inner ℝ n z ∧ r < ‖z‖ ∧ ‖z‖ < s

structure Drawing (T : PeriodicTriangulation) (n : ℂ) (r s : ℝ) where
  f : Cuts T n r s
  vertices : ∀ v, retained T n r s v → v ∈ keep T s
  ends : ∀ e, validPort T n r s e → e ∈ ports T s
  internal : ∀ u v, coreEdge T n r s u v → ∀ z ∈ closedSeg (T.pos u) (T.pos v), inRect n r s z
  disjoint : Pairwise fun e e' => Disjoint (stub e f) (stub e' f)
  no_vertex : ∀ e v, T.pos v ∉ stub e f
  no_edge : ∀ e u v, coreEdge T n r s u v → Disjoint (stub e f) (openSeg (T.pos u) (T.pos v))
  normal : ∀ e z, z ∈ stub e f → 0 < inner ℝ n z
  order : ∀ e : EndPoint T n r s, e.val.1 = true →
    ∀ z ∈ openSeg (T.pos e.val.2.1) (T.pos e.val.2.2), ‖z‖ = s → z = foot e f
end
variable {n : ℂ} {r s : ℝ}
structure Route (T : PeriodicTriangulation) (n : ℂ) (r s : ℝ) where
  lo : EndPoint T n r s
  hi : EndPoint T n r s
  source : lo.val.1 = false
  target : hi.val.1 = true
  path : T.G.Walk lo.val.2.1 hi.val.2.1
  simple : path.IsPath
  vertices : ∀ u ∈ path.support, retained T n r s u
  edges : ∀ u v, Count.UsesStep path.support u v → ¬ dips T r u v

def drawn (D : Drawing T n r s) (word : Fin 3 → Bool) : Set (Samples T s) :=
  {a | ∃ w : Fin 3 → Route T n r s,
    Pairwise (fun i j => Disjoint {v | v ∈ (w i).path.support} {v | v ∈ (w j).path.support}) ∧
    StrictMono (fun i => abscissa n (foot (w i).hi D.f)) ∧
    (∀ i, ∀ v ∈ (w i).path.support, (paint T s a).1 v = word i) ∧
    (∀ i, (paint T s a).2 (w i).lo.val = word i ∧ (paint T s a).2 (w i).hi.val = word i)}

def RectangleEquality (T : PeriodicTriangulation) : Prop :=
  ∀ n : ℂ, ‖n‖ = 1 → ∀ r s : ℝ, 0 < r → r < s → ∀ D : Drawing T n r s,
    ∀ w, (coinLaw T s).real (drawn D w) = (coinLaw T s).real (drawn D word3BWB)
end Collar

/- Cyclic face boundaries, the no-bypass criterion and directed tags. -/
namespace Block
variable {V : Type} (G : SimpleGraph V)
def Strong (K : Set V) : Prop :=
  ∀ z a b : V, a ∈ K → b ∈ K → a ≠ z → b ≠ z →
    ∃ w : G.Walk a b, ∀ t ∈ w.support, t ∈ K ∧ t ≠ z

structure Cycle (h : V) where
  a : V
  b : V
  different : a ≠ b
  out : G.Adj h a
  back : G.Adj b h
  path : G.Walk a b
  simple : path.IsPath
  avoids : h ∉ path.support
variable {G} {h : V}
def Cycle.points (Q : Cycle G h) : Set V := {v | v = h ∨ v ∈ Q.path.support}

def Cycle.step (Q : Cycle G h) (u v : V) : Prop :=
  (u = h ∧ v = Q.a) ∨ (u = Q.b ∧ v = h) ∨ UsesStep Q.path.support u v
variable (S : FiniteSphericalTriangulation)
def side (u v : S.V) (t : S.F) (j : Fin 3) : Prop :=
  S.verts t (j+2) = u ∧ S.verts t (j+1) = v

def boundary (F : Set S.F) (u v : S.V) : Prop :=
  ∃ t j, side S u v t j ∧ t ∈ F ∧ (S.oppSpoke (t,j)).1 ∉ F

def openEdge (F : Set S.F) (u v : S.V) : Prop :=
  ∃ t j, side S u v t j ∧ t ∈ F ∧ (S.oppSpoke (t,j)).1 ∈ F

def incident (F : Set S.F) (v : S.V) : Prop :=
  ∃ t ∈ F, ∃ j, S.verts t j = v

def route (K : Set S.V) (t u : S.F) : Prop :=
  ∃ j : Fin 3, (S.oppSpoke (t,j)).1 = u ∧
    ¬(S.verts t (j+2) ∈ K ∧ S.verts t (j+1) ∈ K)

def face (K : Set S.V) (t : S.F) := {u | Relation.ReflTransGen (route S K) t u}

def atLeastThree (K : Set S.V) : Prop := ∃ a ∈ K, ∃ b ∈ K, ∃ d ∈ K, a ≠ b ∧ a ≠ d ∧ b ≠ d

def FaceTheorem : Prop :=
  ∀ K : Set S.V, Strong S.G K → atLeastThree S K → ∀ t : S.F,
    let F := face S K t
    (∀ x ∈ K, ∀ y ∈ K, ¬ openEdge S F x y) ∧
    ∀ x ∈ K, incident S F x → ∃ P : Cycle S.G x, P.points ⊆ K ∧
      ∀ u v, P.step u v ↔ boundary S F u v

def RimCriterion : Prop :=
  ∀ (ω : S.V → Bool) (c : Bool) (x : S.V) (P : Cycle S.G x) (F : Set S.F),
    (∀ u v, P.step u v ↔ boundary S F u v) →
    (∀ v ∈ P.points, ω v = c) → (∃ v ∉ P.points, incident S F v ∧ ω v = !c) →
    (¬ ∃ a ∈ P.points, ∃ b ∈ P.points, a ≠ b ∧ ∃ q : S.G.Walk a b,
      q.IsPath ∧ (∀ v ∈ q.support, ω v = c) ∧
      (∀ v ∈ q.support, v ≠ a → v ≠ b → v ∉ P.points) ∧
      ∀ u v, UsesStep q.support u v → openEdge S F u v) →
    ∃ L ∈ S.labelsOf ω, ∀ u v, taggedEdge S L u v ↔ P.step u v
end Block

/- Disk and single cone of the first companion. -/
structure Disk (p : Patch T) where
  inside : Set T.V
  boundary : Set T.V
  disjoint : Disjoint inside boundary
  separates : ∀ v ∈ inside, ∀ w, T.G.Adj v w → w ∈ inside ∪ boundary
  inner : ∀ v, ‖T.pos v - p.x‖ < p.R - 2*p.d → v ∈ inside
  outer : ∀ v ∈ inside ∪ boundary, ‖T.pos v - p.x‖ ≤ p.R + 2*p.d
section
variable {P : List T.V}
def cycleVertex (hP : T.IsSimplePrimalCycle P) (i : ℕ) : T.V :=
  P[i % P.length]'(Nat.mod_lt _
    (lt_of_lt_of_le (by decide : 0 < 3) hP.1))
end
variable {p : Patch T}
open scoped Sym2
structure Frontier (p : Patch T) where
  D : FixedChart.Disk p
  cycle : List T.V
  simple : T.IsSimplePrimalCycle cycle
  on : ∀ v, v ∈ D.boundary ↔ v ∈ cycle

def Frontier.atIndex (B : Frontier p) (n : ℕ) := cycleVertex B.simple n

structure Cone (B : Frontier p) (E : Set (Sym2 T.V)) (O : Finset T.F) where
  S : FiniteSphericalTriangulation
  U : Finset T.V
  vertex : S.V ≃ (↥U ⊕ Unit)
  vertices : ∀ v, v ∈ U ↔ v ∈ B.D.inside ∪ B.D.boundary
  edges : ∀ a b : ↥U,
    S.G.Adj (vertex.symm (Sum.inl a)) (vertex.symm (Sum.inl b)) ↔
      T.G.Adj a.val b.val ∧ s(a.val,b.val) ∈ E
  embed : T.V → S.V
  same : ∀ z ∈ U, ∀ u : ↥U, u.val = z → embed z = vertex.symm (Sum.inl u)
  face : (↥O ⊕ ↥B.cycle.toFinset) ≃ S.F
  old : ∀ t : ↥O, S.verts (face (Sum.inl t)) = embed ∘ T.triVerts t.val
  link : ∀ k : ℕ, ∀ v : ↥B.cycle.toFinset, v.val = B.atIndex k →
    S.verts (face (Sum.inr v)) =
      ![vertex.symm (Sum.inr ()), embed (B.atIndex (k+1)), embed (B.atIndex k)]

structure Polygon (p : Patch T) where
  B : Frontier p
  edges : Set (Sym2 T.V)
  old : Finset T.F
  cone : Cone B edges old
  lifts : ∀ v ∈ B.D.inside, ∀ u, T.G.Adj v u → s(v,u) ∈ edges
  covered : ∀ v u, T.G.Adj v u → s(v,u) ∈ edges →
    ∃ t ∈ old, ∃ j : Fin 3, s(T.triVerts t (j+2),T.triVerts t (j+1)) = s(v,u)
  interior : ∀ t : T.F, (∀ j, T.triVerts t j ∈ B.D.inside) → t ∈ old
  vertices : ∀ t ∈ old, ∀ j, T.triVerts t j ∈ B.D.inside ∪ B.D.boundary

def ConeExistence (T : PeriodicTriangulation) : Prop :=
  ∀ p : Patch T, p.d = T.dMax → Nonempty (Polygon p)

namespace Chain
variable {V : Type}
def edge (f : V → V → ℤ) (x y : V) : ℤ := f x y - f y x

def triangle (f : V → V → ℤ) (verts : Fin 3 → V) : ℤ :=
  ∑ j : Fin 3, edge f (verts (j+2)) (verts (j+1))

def walk (f : V → V → ℤ) : List V → ℤ
  | [] => 0
  | [_] => 0
  | x :: y :: L => edge f x y + walk f (y::L)

def test (u v : V) : V → V → ℤ := fun x y => if x = u ∧ y = v then 1 else 0
end Chain

namespace Winding
open Chain _root_.FixedChart.Count

variable {T : PeriodicTriangulation} {p : Patch T} {a b : T.V}

def current (q r : T.G.Walk a b) (f : T.V → T.V → ℤ) :=
  walk f q.support - walk f r.support

def jordan (q r : T.G.Walk a b) : Prop :=
  a ≠ b ∧ q.IsPath ∧ r.IsPath ∧
    (∀ z ∈ q.support, z ∈ r.support → z = a ∨ z = b) ∧
    (∃ z ∈ q.support, z ∉ r.support) ∨
  a ≠ b ∧ q.IsPath ∧ r.IsPath ∧
    (∀ z ∈ q.support, z ∈ r.support → z = a ∨ z = b) ∧
    (∃ z ∈ r.support, z ∉ q.support)

/-- Ordinary winding number, positive clockwise to agree with
`Chain.triangle`. One realization uses a generic outward ray from the interior
of face t. Take `ray t u v` to count a left-to-right crossing of this ray.
The subtraction in `Chain.edge` gives the signed count. The fields below
specify only the required identities and separation properties. -/
structure Index (T : PeriodicTriangulation) where
  ray : T.F → T.V → T.V → ℤ
  unit : ∀ t u, triangle (ray t) (T.triVerts u) = if u = t then 1 else 0
  jump : ∀ {a b : T.V} (q r : T.G.Walk a b) t j,
    current q r (ray t) - current q r (ray (T.oppSpoke (t,j)).1) =
      current q r (test (T.triVerts t (j+2)) (T.triVerts t (j+1)))
  away : ∀ {a b : T.V} (q r : T.G.Walk a b) z, z ∉ q.support → z ∉ r.support →
    ∀ t i u j, T.triVerts t i = z → T.triVerts u j = z →
      current q r (ray t) = current q r (ray u)
  simple : ∀ {a b : T.V} (q r : T.G.Walk a b), jordan q r →
    ∃ (K : Finset T.F) (d : ℤ),
      (∀ t, current q r (ray t) = if t ∈ K then d else 0) ∧
      (T.dualGraph.induce (K : Set T.F)ᶜ).Preconnected
end Winding

/-- The almost-sure version of the planar rim facts from I, Lemma 2.7
and Proposition 2.14. This includes zero total displacement also for
an isolated open edge. -/
def TypicalRims (T : PeriodicTriangulation) : Prop :=
  ∀ᵐ ω ∂T.critMeasure, ∀ l : T.Label, T.IsActiveLabel ω l →
    ((∃ t : T.F, ¬ T.vertexOnDualSet l.1 t ∧ ∃ j : Fin 3, (t,j) ∈ l.2) →
      ∃ (c : Bool) (P : List T.V), T.IsRimOfLabel ω c l P ∧
        ∀ (d : Bool) (Q : List T.V), T.IsRimOfLabel ω d l Q → d = c ∧ P.IsRotated Q) ∧
    T.VfieldInf (fun _ => 1) ω l = 0

open Block
/-- Theorem 2.1. Let d bound the edge lengths and let R ≥ 100d.
The deterministic weights have finite support on faces with barycenters
strictly inside radius R/5. Freeze the closed disk of radius R + 3d.
Maximize over extensions with finite clusters, counting all rims leaving
the closed disk of radius 2R. The maximum is attained. For every positive
real order q, the q-th root of the expected q-th power of the square root
of this maximum energy is at most a constant times the Euclidean norm
of the weights. Each rim sum uses the conjugate third-root phases.
The constant depends only on the triangulation and the order.
Inputs are vertex coverage, polygonal winding numbers, the face theorem
and rim criterion on every finite triangulated sphere, single-cone
existence at the maximal edge length, all-scales RSW, Reimer's inequality,
ordered crossings, alternating arms and almost-sure component rims. -/
theorem maximal_inequality (hc : VertexCovered T) (wind : Nonempty (Winding.Index T))
    (hf : ∀ S, FaceTheorem S) (hcrit : ∀ S, RimCriterion S)
    (cone : VertexCovered T → ConeExistence T)
    (rsw : AllScalesRSWStatement T) (bk : ReimerInequality T PeriodicTriangulation.halfParam)
    (eq : Collar.RectangleEquality T) (alt : Collar.AlternatingSimpleBound T)
    (hrim : TypicalRims T) :
    Maximal T ∧ ∀ (p : Patch T) ω, WholeMaximum p ω := by
  sorry

end FixedChart
end
