module
public import PercolationRSW.Foundations

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

@[expose] public section

/-!
# Core Definitions for All-Scales Euclidean RSW and Universal Arm Bounds

This file collects all shared definitions for the Lean 4 formalization of
*All-Scales Euclidean RSW and Universal Arm Bounds for Site Percolation on Periodic Planar
Triangulations*:

- Complex triangle geometry (`omega3`, `triSignedArea`, `triArea`, `triDiam`, clockwise side
  vectors `clockwiseSide`, Fourier coefficients `pCoeff`, `qCoeff`, closed/open triangles).
- Periodic planar triangulations (`PeriodicTriangulation`, Definition 2.1), fundamental-domain
  constants (`fundArea`, `dMax`, `aMin`, `dLambda`), microscopic energy densities (`Ap`, `Aq`,
  `Apq`), and critical site percolation measure (`percMeasure`, `critMeasure`).
- Finite simple spherical triangulations (`FiniteSphericalTriangulation`, Section 2.1),
  trivalent dual rotation systems, occupied dual edge sets, even subgraphs, two-defect subgraphs,
  circuit-component labels, indicator vectors `H`, two-point function `K`, orthogonal fields `Z_t`,
  displacement fields `U_λ`, `Q_λ`, `V_λ`.
- Euclidean rectangles, horizontal/vertical crossings (`H_B`, `V_B`, `H_W`, `V_W`), annulus
  circuits, bulk and rotated half-plane arm events (`armEvent`, `halfPlaneArmEvent`), separated
  landing-arc arm events, disjoint witness occurrence (`disjointOccur`), and local near-return
  witness events (`nearReturnWitness`).
- Typed external published theorem hypotheses (`BollobasRiordanLR`, `ReimerInequality`).
-/

namespace PercolationRSW

open scoped BigOperators ComplexConjugate ENNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Complex Triangle Geometry and Third Root of Unity -/



/-- Unsigned Euclidean area of a triangle `v : Fin 3 → ℂ`. -/
noncomputable def triArea (v : Fin 3 → ℂ) : ℝ :=
  |triSignedArea v|










/-! ### 2. Periodic Planar Triangulations (Definition 2.1) -/



namespace PeriodicTriangulation



/-- Fundamental domain area `|ℂ / Λ| = ∑_{t ∈ ℱ} Area(t)`. -/
noncomputable def fundArea (T : PeriodicTriangulation) : ℝ :=
  ∑ t ∈ T.fundFaces, triArea (T.triPos t)


/-- Minimum triangle area `a_min = min_{t ∈ ℱ} Area(t)`. -/
noncomputable def aMin (T : PeriodicTriangulation) : ℝ :=
  T.fundFaces.inf' T.fundFaces_nonempty (fun t => triArea (T.triPos t))


/-- Microscopic density `A_p = (3 / (4 |ℂ/Λ|)) ∑_{t ∈ ℱ} |p_t|^2` (eq. (2.11)). -/
noncomputable def Ap (T : PeriodicTriangulation) : ℝ :=
  (3 / (4 * T.fundArea)) * ∑ t ∈ T.fundFaces, ‖pCoeff (T.triPos t)‖ ^ 2

/-- Microscopic density `A_q = (3 / (4 |ℂ/Λ|)) ∑_{t ∈ ℱ} |q_t|^2` (eq. (2.11)). -/
noncomputable def Aq (T : PeriodicTriangulation) : ℝ :=
  (3 / (4 * T.fundArea)) * ∑ t ∈ T.fundFaces, ‖qCoeff (T.triPos t)‖ ^ 2

/-- Microscopic cross-density `A_{pq} = (3 / (4 |ℂ/Λ|)) ∑_{t ∈ ℱ} p_t q_t` (eq. (2.11)). -/
noncomputable def Apq (T : PeriodicTriangulation) : ℂ :=
  ((3 / (4 * T.fundArea) : ℝ) : ℂ) * ∑ t ∈ T.fundFaces, pCoeff (T.triPos t) * qCoeff (T.triPos t)




end PeriodicTriangulation

/-! ### 3. Finite Simple Spherical Triangulations and Dual Rotation Systems (§2.1) -/



namespace FiniteSphericalTriangulation



/-- Primal edge crossed by spoke `(t, j)`. -/
def primalEdgeOfSpoke (T : FiniteSphericalTriangulation) (d : T.F × Fin 3) : Sym2 T.V :=
  s(T.verts d.1 (d.2 + 1), T.verts d.1 (d.2 + 2))



/-- Even-degree dual subgraphs of `Γ_sph`: subsets `S ⊆ E(Γ_sph)` such that every dual vertex
`t ∈ F` is incident to an even number (`0` or `2`) of edges in `S`. -/
def IsEvenDualSubgraph (T : FiniteSphericalTriangulation) (S : Finset (Sym2 T.F)) : Prop :=
  S ⊆ T.dualGraph.edgeFinset ∧
    ∀ t : T.F, Even (Finset.univ.filter (fun j : Fin 3 => T.dualEdgeOfSpoke (t, j) ∈ S)).card

instance instDecidableIsEvenDualSubgraph (T : FiniteSphericalTriangulation)
    (S : Finset (Sym2 T.F)) : Decidable (T.IsEvenDualSubgraph S) := by
  unfold IsEvenDualSubgraph
  infer_instance

/-- The finite set of all even-degree dual subgraphs of `Γ_sph`. -/
def evenDualSubgraphs (T : FiniteSphericalTriangulation) : Finset (Finset (Sym2 T.F)) :=
  T.dualGraph.edgeFinset.powerset.filter T.IsEvenDualSubgraph




/-- A simple dual circuit `L` is occupied in `S` if `L ⊆ S`. -/
def circuitOccupiedIn {T : FiniteSphericalTriangulation} (L S : Finset (Sym2 T.F)) : Prop :=
  L ⊆ S

/-- Two-point circuit-component correlation `K(d₁, d₂) = ⟨H(m(d₁)), H(m(d₂))⟩` on `T_sph`
under the uniform 2-coloring law `ℙ_sph`. -/
noncomputable def Kcorr (T : FiniteSphericalTriangulation) (d₁ d₂ : T.F × Fin 3) : ℝ := by
  classical
  exact (1 / (2 ^ Fintype.card T.V : ℝ)) *
    ∑ ω : T.V → Bool,
      ((Finset.univ.filter (fun L : Finset (Sym2 T.F) =>
        T.IsSimpleDualCircuit L ∧ L ⊆ T.occupiedDualEdges ω ∧
          T.spokeInSameComp L d₁ d₂)).card : ℝ)

/-- Inner product `⟨Z_t, Z_u⟩ = ∑_{j,k : Fin 3} ω^{j - k} K((t, j), (u, k))` of the orthogonal
field vectors `Z_t = ∑_{j=0}^2 ω^j H(m_j(t))` (Proposition 2.4). -/
noncomputable def innerZ (T : FiniteSphericalTriangulation) (t u : T.F) : ℂ :=
  ∑ j : Fin 3, ∑ k : Fin 3,
    (omega3 ^ (j.val : ℕ)) * (starRingEnd ℂ (omega3 ^ (k.val : ℕ))) *
      ((T.Kcorr (t, j) (u, k) : ℝ) : ℂ)

/-- Planar triangle embedding data on a subset `F_pl ⊆ F` of a finite spherical triangulation. -/
structure PlanarPatch (T : FiniteSphericalTriangulation) where
  Fpl : Finset T.F
  embed : T.V → ℂ
  pos_area : ∀ t ∈ Fpl, 0 < triSignedArea (fun j => embed (T.verts t j))

/-- Triangle `t` is tagged at spoke `j` by `L` in configuration `ω`. -/
def isTaggedAt (T : FiniteSphericalTriangulation) (ω : T.V → Bool)
    (L : Finset (Sym2 T.F)) (t : T.F) (j : Fin 3) : Prop :=
  T.IsSimpleDualCircuit L ∧ L ⊆ T.occupiedDualEdges ω ∧
    T.vertexOnDualSet L t ∧ T.dualEdgeOfSpoke (t, j) ∉ L

/-- Component indicator `(Z_t)_λ` evaluated at a label `λ = (L, C)`. -/
noncomputable def Zval (T : FiniteSphericalTriangulation) (ω : T.V → Bool)
    (L : Finset (Sym2 T.F)) (C : Set (T.F × Fin 3)) (t : T.F) : ℂ := by
  classical
  exact ∑ j : Fin 3, omega3 ^ (j.val : ℕ) *
    (if T.dualEdgeOfSpoke (t, j) ∉ L ∧ (t, j) ∈ C ∧
        T.IsSimpleDualCircuit L ∧ L ⊆ T.occupiedDualEdges ω then (1 : ℂ) else 0)


/-- Displacement field `U_λ(g) = ∑_{t ∈ F_pl} g(t) p_t (Z_t)_λ` (eq. (2.4)). -/
noncomputable def Ufield (T : FiniteSphericalTriangulation) (P : T.PlanarPatch)
    (g : T.F → ℂ) (ω : T.V → Bool) (lam : Finset (Sym2 T.F) × Finset (T.F × Fin 3)) : ℂ :=
  ∑ t ∈ P.Fpl, g t * pCoeff (fun j => P.embed (T.verts t j)) *
    T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t

/-- Displacement field `Q_λ(g) = ∑_{t ∈ F_pl} g(t) q_t conj((Z_t)_λ)` (eq. (2.4)). -/
noncomputable def Qfield (T : FiniteSphericalTriangulation) (P : T.PlanarPatch)
    (g : T.F → ℂ) (ω : T.V → Bool) (lam : Finset (Sym2 T.F) × Finset (T.F × Fin 3)) : ℂ :=
  ∑ t ∈ P.Fpl, g t * qCoeff (fun j => P.embed (T.verts t j)) *
    starRingEnd ℂ (T.Zval ω lam.1 (lam.2 : Set (T.F × Fin 3)) t)

/-- Displacement field `V_λ(g) = U_λ(g) + Q_λ(g)` (eq. (2.4)). -/
noncomputable def Vfield (T : FiniteSphericalTriangulation) (P : T.PlanarPatch)
    (g : T.F → ℂ) (ω : T.V → Bool) (lam : Finset (Sym2 T.F) × Finset (T.F × Fin 3)) : ℂ :=
  T.Ufield P g ω lam + T.Qfield P g ω lam

end FiniteSphericalTriangulation

/-! ### 4. Rectangles, Crossings, Annulus Circuits, and Arm Events (§2.2–2.3) -/












/-- Horizontal black crossing probability `h_θ(a, b) = ℙ_p(H_B(R_θ(a, b)))`. -/
noncomputable def hProb (T : PeriodicTriangulation) (p : unitInterval) (θ a b : ℝ) : ℝ :=
  (T.percMeasure p).real (horizBlackCross T θ 0 a b)

/-- Vertical black crossing probability `v_θ(a, b) = ℙ_p(V_B(R_θ(a, b)))`. -/
noncomputable def vProb (T : PeriodicTriangulation) (p : unitInterval) (θ a b : ℝ) : ℝ :=
  (T.percMeasure p).real (vertBlackCross T θ 0 a b)



/-- Rotated upper half-plane `H_φ = e^{iφ} {z : Im z > 0}`. -/
noncomputable def rotHalfPlane (φ : ℝ) : Set ℂ :=
  {z | 0 < (Complex.exp (-(φ * Complex.I)) * z).im}

/-- A single primal arm of color `c` across `B(x, R) \ B(x, r)` (restricted to a subset `U ⊆ ℂ`,
e.g. `Set.univ` for bulk or `rotHalfPlane φ` for half-plane). -/
def IsArmIn (T : PeriodicTriangulation) (U : Set ℂ) (c : Bool) (x : ℂ) (r R : ℝ)
    (ω : T.V → Bool) (l : List T.V) : Prop :=
  ∃ hlen : 2 ≤ l.length, l.Nodup ∧ IsVertexWalk T.G l ∧
    (∀ v ∈ l, ω v = c ∧ T.pos v ∈ U) ∧
    (∀ (i : ℕ) (h0 : 0 < i) (hi : i + 1 < l.length),
      r ≤ ‖T.pos l[i] - x‖ ∧ ‖T.pos l[i] - x‖ < R) ∧
    (∃ u : T.V, (u = l[0]'(by omega) ∨ T.G.Adj u (l[0]'(by omega))) ∧ ‖T.pos u - x‖ < r) ∧
    (∃ w : T.V, (w = l[l.length - 1]'(by omega) ∨ T.G.Adj w (l[l.length - 1]'(by omega))) ∧
      R ≤ ‖T.pos w - x‖)

/-- Cyclic angle of a nonzero complex number in `[0, 2π)` via `Complex.arg`. -/
noncomputable def posAngle (z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg z then Complex.arg z else Complex.arg z + 2 * Real.pi

/-- Bulk `j`-arm event `A_{j, word}(x; r, R)` for a color sequence `word : Fin j → Bool`:
`j` pairwise vertex-disjoint arms across `B(x, R) \ B(x, r)` strictly ordered counterclockwise
around `x` by their outer-endpoint angles (up to cyclic shift). -/
noncomputable def armEvent (T : PeriodicTriangulation) {j : ℕ} (word : Fin j → Bool)
    (x : ℂ) (r R : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ (arms : Fin j → List T.V) (shift : Fin j),
    (∀ i, IsArmIn T Set.univ (word (i + shift)) x r R ω (arms i)) ∧
    (∀ i₁ i₂, i₁ ≠ i₂ → ∀ v ∈ arms i₁, v ∉ arms i₂) ∧
    (∀ i₁ i₂ : Fin j, i₁.val < i₂.val →
      ∀ v₁ ∈ (arms i₁).getLast?, ∀ v₂ ∈ (arms i₂).getLast?,
        posAngle (T.pos v₁ - x) < posAngle (T.pos v₂ - x))}

/-- Rotated half-plane `j`-arm event `A_{j, word}^{+, φ}(x; r, R)` in `H_φ` for linearly ordered
`word : Fin j → Bool` (strict right-to-left / counterclockwise order along `∂B(x, R) ∩ H_φ`). -/
noncomputable def halfPlaneArmEvent (T : PeriodicTriangulation) (φ : ℝ) {j : ℕ}
    (word : Fin j → Bool) (x : ℂ) (r R : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ (arms : Fin j → List T.V),
    (∀ i, IsArmIn T (rotHalfPlane φ) (word i) x r R ω (arms i)) ∧
    (∀ i₁ i₂, i₁ ≠ i₂ → ∀ v ∈ arms i₁, v ∉ arms i₂) ∧
    (∀ i₁ i₂ : Fin j, i₁.val < i₂.val →
      ∀ v₁ ∈ (arms i₁).getLast?, ∀ v₂ ∈ (arms i₂).getLast?,
        posAngle (Complex.exp (-(φ * Complex.I)) * (T.pos v₁ - x)) <
        posAngle (Complex.exp (-(φ * Complex.I)) * (T.pos v₂ - x)))}

/-- A single primal arm of color `c` across `B(x, R) \ B(x, r)` inside `U ⊆ ℂ` allowing opposite-
colored defect sites inside the finite set `defects` (Proposition 2.16(4)). -/
def IsArmInWithDefects (T : PeriodicTriangulation) (U : Set ℂ) (c : Bool) (x : ℂ) (r R : ℝ)
    (ω : T.V → Bool) (defects : Finset T.V) (l : List T.V) : Prop :=
  ∃ hlen : 2 ≤ l.length, l.Nodup ∧ IsVertexWalk T.G l ∧
    (∀ v ∈ l, (ω v = c ∨ v ∈ defects) ∧ T.pos v ∈ U) ∧
    (∀ (i : ℕ) (h0 : 0 < i) (hi : i + 1 < l.length),
      r ≤ ‖T.pos l[i] - x‖ ∧ ‖T.pos l[i] - x‖ < R) ∧
    (∃ u : T.V, (u = l[0]'(by omega) ∨ T.G.Adj u (l[0]'(by omega))) ∧ ‖T.pos u - x‖ < r) ∧
    (∃ w : T.V, (w = l[l.length - 1]'(by omega) ∨ T.G.Adj w (l[l.length - 1]'(by omega))) ∧
      R ≤ ‖T.pos w - x‖)

/-- Bulk `j`-arm event allowing at most `d` opposite-colored defect sites in total across all `j`
arms (Proposition 2.16(4)). -/
noncomputable def armEventWithDefects (T : PeriodicTriangulation) {j : ℕ} (word : Fin j → Bool)
    (d : ℕ) (x : ℂ) (r R : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ (defects : Finset T.V) (arms : Fin j → List T.V) (shift : Fin j),
    defects.card ≤ d ∧
    (∀ i, IsArmInWithDefects T Set.univ (word (i + shift)) x r R ω defects (arms i)) ∧
    (∀ i₁ i₂, i₁ ≠ i₂ → ∀ v ∈ arms i₁, v ∉ arms i₂) ∧
    (∀ i₁ i₂ : Fin j, i₁.val < i₂.val →
      ∀ v₁ ∈ (arms i₁).getLast?, ∀ v₂ ∈ (arms i₂).getLast?,
        posAngle (T.pos v₁ - x) < posAngle (T.pos v₂ - x))}

/-- Rotated half-plane `j`-arm event in `H_φ` allowing at most `d` defect sites in total across
all `j` arms (Proposition 2.16(4)–(5)). -/
noncomputable def halfPlaneArmEventWithDefects (T : PeriodicTriangulation) (φ : ℝ) {j : ℕ}
    (word : Fin j → Bool) (d : ℕ) (x : ℂ) (r R : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ (defects : Finset T.V) (arms : Fin j → List T.V),
    defects.card ≤ d ∧
    (∀ i, IsArmInWithDefects T (rotHalfPlane φ) (word i) x r R ω defects (arms i)) ∧
    (∀ i₁ i₂, i₁ ≠ i₂ → ∀ v ∈ arms i₁, v ∉ arms i₂) ∧
    (∀ i₁ i₂ : Fin j, i₁.val < i₂.val →
      ∀ v₁ ∈ (arms i₁).getLast?, ∀ v₂ ∈ (arms i₂).getLast?,
        posAngle (Complex.exp (-(φ * Complex.I)) * (T.pos v₁ - x)) <
        posAngle (Complex.exp (-(φ * Complex.I)) * (T.pos v₂ - x)))}

/-- Bulk `j`-arm probability `α_{j, word}^{(p)}(r, R) = sup_{x ∈ ℂ} ℙ_p(A_{j, word}(x; r, R))`
(with convention `1` when `R ≤ r`). -/
noncomputable def alphaArm (T : PeriodicTriangulation) (p : unitInterval) {j : ℕ}
    (word : Fin j → Bool) (r R : ℝ) : ℝ :=
  if R ≤ r then 1 else ⨆ x : ℂ, (T.percMeasure p).real (armEvent T word x r R)

/-- Rotated half-plane `j`-arm probability `α_{j, word}^{+, φ, (p)}(r, R)`. -/
noncomputable def alphaHalfPlane (T : PeriodicTriangulation) (p : unitInterval) (φ : ℝ) {j : ℕ}
    (word : Fin j → Bool) (r R : ℝ) : ℝ :=
  if R ≤ r then 1
  else ⨆ t : ℝ, (T.percMeasure p).real
        (halfPlaneArmEvent T φ word (Complex.exp (φ * Complex.I) * (t : ℂ)) r R)

/-- Standard color words: `σ₁ = (B)`, `σ₄ = (B, W, B, W)`, `σ₅ = (B, B, W, B, W)`,
`σ₂_{BW} = (B, W)`, `σ₃_{BWB} = (B, W, B)`, `σ₃_{WBW} = (W, B, W)`. -/
def word1B : Fin 1 → Bool := ![true]
def word1W : Fin 1 → Bool := ![false]
def word4Alt : Fin 4 → Bool := ![true, false, true, false]
def word5Poly : Fin 5 → Bool := ![true, true, false, true, false]
def word5PolyDual : Fin 5 → Bool := ![false, false, true, false, true]
def word2BW : Fin 2 → Bool := ![true, false]
def word2WB : Fin 2 → Bool := ![false, true]
def word3WBW : Fin 3 → Bool := ![false, true, false]

/-- Angular boundary arc `[a, b]` on the circle of angles `[0, 2π)`. -/
structure AngleArc where
  lo : ℝ
  hi : ℝ
  lo_nonneg : 0 ≤ lo
  hi_le : hi ≤ 2 * Real.pi
  lo_lt_hi : lo < hi

/-- A sequence of `j` counterclockwise-ordered disjoint boundary arcs with angular widths and
cyclic gaps at least `η > 0`. -/
def IsSeparatedArcs {j : ℕ} (η : ℝ) (arcs : Fin j → AngleArc) : Prop :=
  0 < η ∧
    (∀ i : Fin j, η ≤ (arcs i).hi - (arcs i).lo) ∧
    (∀ i₁ i₂ : Fin j, i₁.val + 1 = i₂.val → (arcs i₁).hi + η ≤ (arcs i₂).lo) ∧
    (∀ h : 0 < j, (arcs ⟨j - 1, by omega⟩).hi + η ≤ (arcs ⟨0, h⟩).lo + 2 * Real.pi)

/-- Separated half-plane arcs inside `(0, π)` maintaining angular distance `≥ η` from `0` and `π`. -/
def IsSeparatedHalfPlaneArcs {j : ℕ} (η : ℝ) (arcs : Fin j → AngleArc) : Prop :=
  0 < η ∧
    (∀ i : Fin j, η ≤ (arcs i).lo ∧ (arcs i).hi ≤ Real.pi - η ∧ η ≤ (arcs i).hi - (arcs i).lo) ∧
    (∀ i₁ i₂ : Fin j, i₁.val + 1 = i₂.val → (arcs i₁).hi + η ≤ (arcs i₂).lo)

/-- Bulk `j`-arm event with prescribed inner and outer landing arcs `arcsIn, arcsOut`. -/
noncomputable def armEventSeparated (T : PeriodicTriangulation) {j : ℕ} (word : Fin j → Bool)
    (arcsIn arcsOut : Fin j → AngleArc) (x : ℂ) (r R : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ arms : Fin j → List T.V,
    (∀ i, IsArmIn T Set.univ (word i) x r R ω (arms i)) ∧
    (∀ i₁ i₂, i₁ ≠ i₂ → ∀ v ∈ arms i₁, v ∉ arms i₂) ∧
    (∀ i, ∀ v ∈ (arms i).head?,
      (arcsIn i).lo ≤ posAngle (T.pos v - x) ∧ posAngle (T.pos v - x) ≤ (arcsIn i).hi) ∧
    (∀ i, ∀ v ∈ (arms i).getLast?,
      (arcsOut i).lo ≤ posAngle (T.pos v - x) ∧ posAngle (T.pos v - x) ≤ (arcsOut i).hi)}

/-- Half-plane `j`-arm event with prescribed inner and outer landing arcs in `H_φ`. -/
noncomputable def halfPlaneArmEventSeparated (T : PeriodicTriangulation) (φ : ℝ) {j : ℕ}
    (word : Fin j → Bool) (arcsIn arcsOut : Fin j → AngleArc) (x : ℂ) (r R : ℝ) :
    Set (T.V → Bool) :=
  {ω | ∃ arms : Fin j → List T.V,
    (∀ i, IsArmIn T (rotHalfPlane φ) (word i) x r R ω (arms i)) ∧
    (∀ i₁ i₂, i₁ ≠ i₂ → ∀ v ∈ arms i₁, v ∉ arms i₂) ∧
    (∀ i, ∀ v ∈ (arms i).head?,
      let a := posAngle (Complex.exp (-(φ * Complex.I)) * (T.pos v - x))
      (arcsIn i).lo ≤ a ∧ a ≤ (arcsIn i).hi) ∧
    (∀ i, ∀ v ∈ (arms i).getLast?,
      let a := posAngle (Complex.exp (-(φ * Complex.I)) * (T.pos v - x))
      (arcsOut i).lo ≤ a ∧ a ≤ (arcsOut i).hi)}



/-- Local near-return witness event `E_ret(x; s, S)` (Lemma 2.23). -/
noncomputable def nearReturnWitness (T : PeriodicTriangulation) (x : ℂ) (s S : ℝ) :
    Set (T.V → Bool) :=
  if S < 40 * s then Set.univ
  else
    disjointOccur (armEvent T word5Poly x (6 * s) (S / 6))
                  (armEvent T word1B x (6 * s) (S / 6)) ∪
    disjointOccur (armEvent T word5PolyDual x (6 * s) (S / 6))
                  (armEvent T word1W x (6 * s) (S / 6))

/-! ### 5. Infinite-Volume Dual Circuits, Rims, and Displacement Fields (§2.1, §2.3) -/

namespace PeriodicTriangulation

lemma fin3_add2_ne_add1 (k : Fin 3) : k + 2 ≠ k + 1 := by
  fin_cases k <;> decide

lemma fin3_opp_impossible (a b : Fin 3) :
    a + 1 = b + 2 → a + 2 = b + 1 → False := by
  fin_cases a <;> fin_cases b <;> decide















/-- Average barycenter `b(λ)` of a finite nonempty tagged triangle set `S : Finset T.F`. -/
noncomputable def avgBarycenter (T : PeriodicTriangulation) (S : Finset T.F) : ℂ :=
  ((S.card : ℝ) : ℂ)⁻¹ * ∑ t ∈ S, T.barycenter t

/-- Diameter `diam(λ)` of a finite nonempty tagged triangle set `S : Finset T.F`. -/
noncomputable def finsetBaryDiam (T : PeriodicTriangulation) (S : Finset T.F)
    (hS : S.Nonempty) : ℝ :=
  (S ×ˢ S).sup' (hS.product hS) (fun p => ‖T.barycenter p.1 - T.barycenter p.2‖)


/-- The closed polygonal curve in `ℂ` traced by a primal vertex list `P`. -/
def polyCycle (T : PeriodicTriangulation) (P : List T.V) : Set ℂ :=
  ⋃ i : Fin P.length,
    closedSeg (T.pos P[i.val])
      (T.pos (P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))))

/-- `U_R ⊆ ℂ \ polyCycle T P` is the canonical open right-hand topological domain of an oriented
simple primal cycle `P`: for every directed edge `P[i] → P[i+1]` and its right-hand triangle `t`
(`triVerts t (j+2) = P[i]`, `triVerts t (j+1) = P[i+1]`), every point of
`openTriangle (T.triPos t)` satisfies `U_R = connectedComponentIn (T.polyCycle P)ᶜ z`. -/
def IsOpenRightDomain (T : PeriodicTriangulation) (P : List T.V) (U_R : Set ℂ) : Prop :=
  ∀ (i : Fin P.length) (t : T.F) (j : Fin 3),
    T.triVerts t (j + 2) = P[i.val] →
    T.triVerts t (j + 1) = P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)) →
    ∀ z ∈ openTriangle (T.triPos t), U_R = connectedComponentIn (T.polyCycle P)ᶜ z


end PeriodicTriangulation

/-! ### 6. External Published Theorem Hypotheses (Typed, Never Axioms) -/

/-- **Bollobás–Riordan (2010)** (`§2`, `Lem. 5.10`, `Thm. 6.3`, arXiv:1001.4674):
critical (`p = 1/2`) site percolation on any periodic planar triangulation `T` satisfies the
large-rectangles property `LR_ρ` for every `ρ > 1` (with constant `c = c(ρ, T) > 0`). -/
def BollobasRiordanLR (T : PeriodicTriangulation) : Prop :=
  ∀ ρ : ℝ, 1 < ρ → ∃ c : ℝ, 0 < c ∧
    ∀ L : ℝ, 100 * (T.dMax + T.dLambda) ≤ L →
      ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ A : ℝ, A₀ ≤ A →
        ∃ m n θ : ℝ, L ≤ m ∧ L ≤ n ∧ m * n = A ∧ 0 ≤ θ ∧ θ < Real.pi ∧
          c ≤ hProb T PeriodicTriangulation.halfParam θ (ρ * m) n ∧
          c ≤ vProb T PeriodicTriangulation.halfParam θ m (ρ * n)


/-- Uniform Euclidean RSW hypothesis up to scale `L₀` at parameter `p ∈ (0, 1)`
(standing hypothesis of Propositions 2.16 and 2.17). -/
def HasUniformEuclideanRSW (T : PeriodicTriangulation) (p : unitInterval) (rStar L₀ : ℝ)
    (cRSW : ℝ → ℝ) : Prop :=
  10 * (T.dMax + T.dLambda) ≤ rStar ∧
    (∀ ρ : ℝ, 0 < ρ → 0 < cRSW ρ ∧ cRSW ρ ≤ 1 / 2) ∧
    ∀ (ρ r θ : ℝ) (x : ℂ), 0 < ρ → rStar ≤ r → r ≤ L₀ → rStar ≤ ρ * r → ρ * r ≤ L₀ →
      let c := cRSW ρ
      let c' := cRSW (1 / ρ)
      c ≤ (T.percMeasure p).real (horizBlackCross T θ x (ρ * r) r) ∧
      (T.percMeasure p).real (horizBlackCross T θ x (ρ * r) r) ≤ 1 - c' ∧
      c ≤ (T.percMeasure p).real (horizWhiteCross T θ x (ρ * r) r) ∧
      (T.percMeasure p).real (horizWhiteCross T θ x (ρ * r) r) ≤ 1 - c'

end PercolationRSW
