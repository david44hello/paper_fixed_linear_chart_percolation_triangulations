module
public import BulkTransport.Defs
public import CriticalCharts.Cardy
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

/-! # Microscopic data, limiting equations and crossing events
Version 1. The spacing is applied to test points, displacements and
diameters. Stationary sums use unit spacing, without changing coordinates. -/

open Filter MeasureTheory PercolationRSW BulkTransport OAI.Cardy
open scoped Topology ComplexConjugate Classical

namespace CriticalCharts
noncomputable section

def chart (μ z : ℂ) : ℂ := z + μ * conj z

def parameter (a b : ℂ) : ℂ := -b / (1 - a)

def relative (w z : ℂ) : ℂ := (z - w) / (1 - z * conj w)

variable (T : PeriodicTriangulation)

/-- A half-open fundamental parallelogram. -/
def cell : Set ℂ :=
  {z | ∃ s ∈ Set.Ico (0 : ℝ) 1, ∃ t ∈ Set.Ico (0 : ℝ) 1,
    z = (s : ℂ) * T.v₁ + (t : ℂ) * T.v₂}

/-- Count each translated label in the period of its mean tagged barycenter. -/
def inCell (ω : T.V → Bool) (l : T.Label) : Prop :=
  T.IsActiveLabel ω l ∧ ∃ (S : Finset T.F) (hS : S.Nonempty),
    (S : Set T.F) = T.taggedFaces l ∧ T.avgBarycenter S ∈ cell T ∧
    0 ≤ T.finsetBaryDiam S hS

def theta : ℝ :=
  T.fundArea⁻¹ * ∫ ω, (∑' l : T.Label, if inCell T ω l then
    ‖T.QfieldInf (fun _ => 1) ω l‖ ^ 2 else 0) ∂T.critMeasure

def theta₂ : ℂ :=
  ((T.fundArea⁻¹ : ℝ) : ℂ) * ∫ ω, (∑' l : T.Label, if inCell T ω l then
    (T.QfieldInf (fun _ => 1) ω l) ^ 2 else 0) ∂T.critMeasure

def excess (z : ℂ) : ℝ :=
  (T.Aq - theta T) + ‖z‖ ^ 2 * (T.Ap - theta T) +
    2 * (conj z * (T.Apq + theta₂ T)).re

def normalized (z : ℂ) : ℝ := excess T z / (1 - ‖z‖ ^ 2)

def crossDensity (z : ℂ) : ℂ :=
  (T.Apq + theta₂ T) + (((T.Ap - theta T) + (T.Aq - theta T) : ℝ) : ℂ) * z +
    conj (T.Apq + theta₂ T) * z ^ 2

def Canonical (w : ℂ) : Prop :=
  ‖w‖ < 1 ∧ crossDensity T w = 0 ∧
    (∀ z : ℂ, ‖z‖ < 1 → crossDensity T z = 0 → z = w) ∧
    (∀ z : ℂ, ‖z‖ < 1 → z ≠ w → normalized T w < normalized T z)

def diskRadius (w : ℂ) : ℝ := normalized T w / (normalized T w + Real.sqrt 3)

def Sharp (z : ℂ) : Prop :=
  ‖z‖ ≤ Real.sqrt (T.Aq / T.Ap) ∧ Real.sqrt (T.Aq / T.Ap) < 1

/-- Proposition 2.8(ii) for every transport subsequence. -/
def RigidityStatement : Prop :=
  ∀ ε, Microscopic ε → ∀ a b, Transports T ε a b →
    let μ := parameter a b
    a.im = 0 ∧ a.re ≤ 0 ∧ a.re ^ 2 - a.re = ‖b‖ ^ 2 ∧ ‖μ‖ < 1 ∧
    (1 - ‖μ‖) / (1 + ‖μ‖) = 1 - 2 * a.re - 2 * ‖b‖ ∧ Sharp T μ

def large (ε b : ℝ) (l : T.Label) : Prop :=
  ∃ (S : Finset T.F) (hS : S.Nonempty),
    (S : Set T.F) = T.taggedFaces l ∧ b ≤ ε * T.finsetBaryDiam S hS

def fieldQ (ε : ℝ) (μ : ℂ) (f : ℂ → ℝ) (ω : T.V → Bool) (l : T.Label) : ℂ :=
  let g : T.F → ℂ := fun t => (f ((ε : ℂ) * T.barycenter t) : ℂ)
  (ε : ℂ) * (T.QfieldInf g ω l + μ * conj (T.UfieldInf g ω l))

def fieldV (ε : ℝ) (μ : ℂ) (f : ℂ → ℝ) (ω : T.V → Bool) (l : T.Label) : ℂ :=
  let g : T.F → ℂ := fun t => (f ((ε : ℂ) * T.barycenter t) : ℂ)
  (ε : ℂ) * chart μ (T.VfieldInf g ω l)

def largeEnergy (μ : ℂ) (f : ℂ → ℝ) (b ε : ℝ) : ℝ :=
  ∫ ω, (∑' l : T.Label, if T.IsActiveLabel ω l ∧ large T ε b l then
    ‖fieldQ T ε μ f ω l‖ ^ 2 else 0) ∂T.critMeasure

def largeProduct (μ : ℂ) (f : ℂ → ℝ) (b ε : ℝ) : ℂ :=
  ∫ ω, (∑' l : T.Label, if T.IsActiveLabel ω l ∧ large T ε b l then
    (fieldV T ε μ f ω l - fieldQ T ε μ f ω l) * fieldQ T ε μ f ω l
    else 0) ∂T.critMeasure

/-- The epsilon bound for a vanishing iterated limsup of errors.
The mesh threshold may depend on the diameter cutoff. -/
def Iterated {E : Type} [MetricSpace E] (F : ℝ → ℝ → E) (a : E) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), dist (F b ε) a < δ

def mass (f : ℂ → ℝ) : ℝ := ∫ z : ℂ, f z ^ 2

/-- The two large-label conclusions of Lemma 2.12. -/
def SubtractionStatement : Prop :=
  (∀ μ : ℂ, 0 ≤ excess T μ) ∧
  ∀ (μ : ℂ) (x : ℂ) (R : ℝ), 0 < R → ∀ f, IsTest x R f →
    Iterated (largeEnergy T μ f) (excess T μ * mass f) ∧
    Iterated (largeProduct T μ f) (crossDensity T μ * (mass f : ℂ))

def DiskStatement : Prop :=
  ∃ w, Canonical T w ∧ 0 ≤ normalized T w ∧ diskRadius T w < 1 ∧
    ∀ ε, Microscopic ε → ∀ a b, Transports T ε a b →
      ‖relative w (parameter a b)‖ ≤ diskRadius T w

/-- The entire polygonal subarc is required to stay in the closed domain.
Each of its segments runs along a black edge, possibly only in part. -/
def blackArc (X : T.V → ℂ) (Q : JordanQuadrilateral) (ω : T.V → Bool) : Prop :=
  ∃ n : ℕ, ∃ z : ℕ → ℂ, z 0 ∈ Q.arcAB ∧ z n ∈ Q.arcCD ∧ 0 < n ∧
    ∀ i < n, closedSeg (z i) (z (i+1)) ⊆ closure Q.domain ∧
      ∃ u v, T.G.Adj u v ∧ ω u = true ∧ ω v = true ∧
        z i ∈ closedSeg (X u) (X v) ∧ z (i+1) ∈ closedSeg (X u) (X v)

def embedding (ε : ℝ) (μ : ℂ) (v : T.V) := chart μ ((ε : ℂ) * T.pos v)

def prob (ε : ℝ) (μ : ℂ) (Q : JordanQuadrilateral) : ℝ :=
  T.critMeasure.real {ω | blackArc T (embedding T ε μ) Q ω}

/-- Cardy convergence of the embedded meshes in the target coordinates. -/
def CardyAlong (ε : ℕ → ℝ) (μ : ℕ → ℂ) : Prop :=
  ∀ Q : JordanQuadrilateral, ∃ x, IsConformalParameter Q x ∧
    Tendsto (fun n => prob T (ε n) (μ n) Q) atTop (𝓝 (cardyIntegral x))

def CardyStatement : Prop :=
  ∀ ε, Microscopic ε → ∀ a b, Transports T ε a b →
    CardyAlong T ε (fun _ => parameter a b)

end
end CriticalCharts
