module
public import CriticalCharts.Defs
public import PercolationRSW.Examples
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

/-! # The three marginal scaling limits
Version 1. Identify each target by the corresponding triangular-lattice
weak limit. The identification of these reference limits with SLE(6),
CLE(6) and the continuum crossing law is external. No joint convergence
or arbitrary choice of a limiting measure enters the comparison. -/

open Filter MeasureTheory PercolationRSW BulkTransport OAI.Cardy Set
open scoped Topology Classical

namespace CriticalCharts
noncomputable section

abbrev Curve := ℝ → ℂ

/-- A piecewise linear path with uniform time steps. -/
def traces (γ : Curve) (n : ℕ) (points : ℕ → ℂ) : Prop :=
  0 < n ∧ ContinuousOn γ (Icc 0 1) ∧
  ∀ i < n, ∀ t ∈ Icc (0 : ℝ) 1, γ ((i + t) / n) =
    (1 - (t : ℂ)) * points i + (t : ℂ) * points (i+1)

def closeCurve (r : ℝ) (γ δ : Curve) : Prop :=
  ∃ h : unitInterval ≃o unitInterval, ∀ t : unitInterval, ‖γ t - δ (h t)‖ < r

def curveTest (F : Curve → ℝ) : Prop :=
  (∀ γ, |F γ| ≤ 1) ∧ ∀ r > 0, ∀ γ δ, closeCurve r γ δ → |F γ - F δ| ≤ r

variable (T : PeriodicTriangulation)

/-- An edge is indexed by the opposite vertex of an oriented face. -/
abbrev Spoke := T.F × Fin 3

def first (e : Spoke T) := T.triVerts e.1 (e.2 + 1)
def last (e : Spoke T) := T.triVerts e.1 (e.2 + 2)

def mid (X : T.V → ℂ) (e : Spoke T) : ℂ := (X (first T e) + X (last T e)) / 2

/-- A step enters a triangle across the black-to-white side and leaves
across the white-to-black side. This keeps black on the left. -/
def step (ω : T.V → Bool) (e f : Spoke T) : Prop :=
  e.1 = f.1 ∧ ω (first T e) = true ∧ ω (last T e) = false ∧
  ω (first T f) = false ∧ ω (last T f) = true

def dualPath (X : T.V → ℂ) (ω : T.V → Bool) (faces : Set T.F)
    (a b : Spoke T) (γ : Curve) : Prop :=
  ∃ (m : ℕ) (i o : ℕ → Spoke T) (z : ℕ → ℂ),
    i 0 = a ∧ o m = b ∧ InjOn (fun k => (i k).1) (Iic m) ∧
    (∀ k < m, i (k+1) = T.oppSpoke (o k)) ∧
    (∀ k ≤ m, (i k).1 ∈ faces ∧ step T ω (i k) (o k) ∧
      z (2*k) = mid T X (i k) ∧
      z (2*k+1) = triBarycenter (X ∘ T.triVerts (i k).1) ∧
      z (2*k+2) = mid T X (o k)) ∧ traces γ (2*m+2) z

/-- A triangulated Jordan disk with two marked boundary edges.
The counterclockwise boundary parameter starts at the midpoint of a,
and the white arc ends at the midpoint of b. -/
structure Disk (X : T.V → ℂ) where
  faces : Finset T.F
  marked : JordanQuadrilateral
  a : Spoke T
  b : Spoke T
  fill : closure marked.domain = ⋃ t ∈ faces, closedTriangle (X ∘ T.triVerts t)
  start : a.1 ∈ faces ∧ (T.oppSpoke a).1 ∉ faces ∧ marked.a = mid T X a
  finish : b.1 ∈ faces ∧ (T.oppSpoke b).1 ∉ faces ∧ marked.b = mid T X b

def wired {X : T.V → ℂ} (D : Disk T X) (ω : T.V → Bool) (v : T.V) : Bool :=
  if X v ∈ D.marked.arcAB then false
  else if X v ∈ frontier D.marked.domain then true else ω v

def approximates (X : ℕ → T.V → ℂ) (Q : JordanQuadrilateral)
    (D : ∀ n, Disk T (X n)) : Prop :=
  (∀ᶠ n in atTop, (D n).marked.tb = Q.tb) ∧
    TendstoUniformlyOn (fun n => (D n).marked.boundary) Q.boundary atTop (Icc 0 1)

def explores (X : ℕ → T.V → ℂ) (D : ∀ n, Disk T (X n))
    (γ : ℕ → (T.V → Bool) → Curve) : Prop :=
  ∀ n ω, dualPath T (X n) (wired T (D n) ω) ((D n).faces : Set T.F)
    (D n).a (D n).b (γ n ω)

def meanLimit {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : ℕ → Ω → ℝ) (s : ℝ) : Prop :=
  (∀ᶠ n in atTop, Integrable (F n) P) ∧ Tendsto (fun n => ∫ ω, F n ω ∂P) atTop (𝓝 s)

def pathLimit (X : ℕ → T.V → ℂ) (Q : JordanQuadrilateral) (F : Curve → ℝ) (s : ℝ) : Prop :=
  (∃ D, approximates T X Q D) ∧ ∀ D, approximates T X Q D →
    (∃ γ, explores T X D γ) ∧ ∀ γ, explores T X D γ →
      meanLimit T.critMeasure (fun n ω => F (γ n ω)) s

/-- Chordal distance on the one-point compactification up to a factor two. -/
def chordal (z w : ℂ) : ℝ :=
  ‖z-w‖ / (Real.sqrt (1+‖z‖^2) * Real.sqrt (1+‖w‖^2))

def closeLoop (r : ℝ) (γ δ : Curve) : Prop :=
  ∃ (s : ℝ) (_ : s ∈ Ico (0 : ℝ) 1) (h : unitInterval ≃o unitInterval),
    ∀ t : unitInterval, chordal (γ t) (δ (Int.fract (s + (h t : ℝ)))) < r

def loops (X : T.V → ℂ) (ω : T.V → Bool) : Set Curve :=
  {γ | ∃ e, dualPath T X ω univ e (T.oppSpoke e) γ}

/-- Both directed Hausdorff bounds for the loop collections. -/
def loopTest (F : Set Curve → ℝ) : Prop :=
  (∀ A, |F A| ≤ 1) ∧ ∀ r > 0, ∀ A B,
    (∀ γ ∈ A, ∃ δ ∈ B, closeLoop r γ δ) →
    (∀ δ ∈ B, ∃ γ ∈ A, closeLoop r δ γ) →
    |F A - F B| ≤ r

abbrev Quad := {q : C(unitInterval × unitInterval, ℂ) // Function.Injective q}

/-- Schramm–Smirnov subbasis on crossing sets: hit an open family or
miss a fixed quad. Only the restrictions to crossing sets matter here. -/
@[instance_reducible] def quadTopology : TopologicalSpace (Set Quad) :=
  TopologicalSpace.generateFrom
    {s | (∃ U : Set Quad, IsOpen U ∧ s = {A | (A ∩ U).Nonempty}) ∨
         (∃ q : Quad, s = {A | q ∉ A})}

/-- Barycentric dual tiles, as unions of the two small triangles at each corner. -/
def blackTiles (X : T.V → ℂ) (ω : T.V → Bool) : Set ℂ :=
  {z | ∃ e : Spoke T, ∃ v, (v = first T e ∨ v = last T e) ∧ ω v = true ∧
    z ∈ closedTriangle ![X v, mid T X e, triBarycenter (X ∘ T.triVerts e.1)]}

def crosses (q : Quad) (s : Set ℂ) : Prop :=
  s ⊆ range q.val ∧ IsCompact s ∧ IsConnected s ∧
    (s ∩ range (fun t => q.val (0,t))).Nonempty ∧
    (s ∩ range (fun t => q.val (1,t))).Nonempty

def crossed (X : T.V → ℂ) (ω : T.V → Bool) : Set Quad :=
  {q | ∃ s ⊆ blackTiles T X ω, crosses q s}

/-- Interior of the crossing-containment order and its closed lower sets. -/
def strictOrder : Set (Quad × Quad) :=
  interior {p | ∀ s, crosses p.2 s → ∃ u ⊆ s, crosses p.1 u}

def quadSpace : Set (Set Quad) :=
  {A | IsClosed A ∧ ∀ q ∈ A, ∀ p, (p,q) ∈ strictOrder → p ∈ A}

def quadTest (F : Set Quad → ℝ) : Prop :=
  (∀ A, |F A| ≤ 1) ∧ @ContinuousOn _ _ quadTopology _ F quadSpace

def embeddings (ε : ℕ → ℝ) (μ : ℕ → ℂ) (n : ℕ) := embedding T (ε n) (μ n)

abbrev reference := regularTriangularLattice

def referenceMesh (n : ℕ) := embedding reference (1 / ((n : ℝ) + 1)) 0

def Marginals (ε : ℕ → ℝ) (μ : ℕ → ℂ) : Prop :=
  let X := embeddings T ε μ
  (∀ Q F, curveTest F → ∃ s, pathLimit T X Q F s ∧ pathLimit reference referenceMesh Q F s) ∧
  (∀ F, loopTest F → ∃ s,
    meanLimit T.critMeasure (fun n ω => F (loops T (X n) ω)) s ∧
    meanLimit reference.critMeasure (fun n ω => F (loops reference (referenceMesh n) ω)) s) ∧
  (∀ F, quadTest F → ∃ s,
    meanLimit T.critMeasure (fun n ω => F (crossed T (X n) ω)) s ∧
    meanLimit reference.critMeasure (fun n ω => F (crossed reference (referenceMesh n) ω)) s)

def ConformalAlong (ε : ℕ → ℝ) (μ : ℕ → ℂ) : Prop :=
  CardyAlong T ε μ ∧ Marginals T ε μ

def FullLimit (w : ℂ) : Prop :=
  ‖w‖ < 1 ∧ ∀ ε, Microscopic ε → ConformalAlong T ε (fun _ => w)

/-- Corollary 2.14 and Theorem 3.1, zero-excess case. -/
def ZeroStatement : Prop :=
  ∀ w, Canonical T w → normalized T w = 0 → FullLimit T w

def symmetry (f : ℂ → ℂ) : Prop :=
  ∃ σ : T.V ≃ T.V, (∀ v, T.pos (σ v) = f (T.pos v)) ∧
    ∀ v w, T.G.Adj (σ v) (σ w) ↔ T.G.Adj v w

def rotates (c α : ℂ) (m : ℕ) : Prop :=
  (m = 3 ∨ m = 4 ∨ m = 6) ∧ IsPrimitiveRoot α m ∧
    symmetry T (fun z => c + α * (z-c))

def dihedral : Prop :=
  ∃ c α u : ℂ, ∃ m : ℕ, (m = 4 ∨ m = 6) ∧ rotates T c α m ∧ ‖u‖ = 1 ∧
    symmetry T (fun z => c + u * starRingEnd ℂ (z-c))

/-- Theorem 1.1. No reflection is required. -/
def TheoremB : Prop :=
  VertexCovered T → (∃ c α m, rotates T c α m) → FullLimit T 0

/-- The compact family, slow variation, and bounds of Theorem 1.2(1). -/
def Charts : Prop :=
  ∃ (w : ℂ) (K : Set ℂ) (μ : ℝ → ℂ), Canonical T w ∧ IsCompact K ∧
    (∀ z ∈ K, Sharp T z ∧ ‖z‖ < 1 ∧ ‖relative w z‖ ≤ diskRadius T w) ∧
    (∀ ε > 0, μ ε ∈ K) ∧
    Tendsto (fun ε => μ (2 * ε) - μ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    (∀ ε, Microscopic ε → ∀ z, Tendsto (μ ∘ ε) atTop (𝓝 z) →
      ConformalAlong T ε (μ ∘ ε))

end
end CriticalCharts
