module

public import PercolationRSW.MainStatements
public import Mathlib.Analysis.Calculus.ContDiff.Defs

@[expose] public section

/-!
# Bulk settings and anisotropic transport

All geometric coordinates below are physical coordinates. The infinite-volume
fields of the companion use unit lattice spacing, hence the extra factor of ε.
In a spherical completion the embedding already contains this factor.
-/

open Filter MeasureTheory ProbabilityTheory PercolationRSW
open scoped ComplexConjugate ENNReal

namespace BulkTransport

noncomputable section

/-- Closed microscopic faces that meet the open agreement ball. -/
def inPatch (T : PeriodicTriangulation) (ε : ℝ) (x : ℂ) (R : ℝ) (t : T.F) : Prop :=
  ∃ z ∈ closedTriangle (T.triPos t), ‖(ε : ℂ) * z - x‖ < 6 * R

/-- A chart on exactly the faces meeting the ball of radius 6R. Its vertices
are identified injectively, and each triangle may choose its first vertex
independently while preserving orientation. Outside vertices have no planar
coordinates in this chart. -/
structure Agreement (T : PeriodicTriangulation) (ε : ℝ) (x : ℂ) (R : ℝ)
    (S : FiniteSphericalTriangulation) where
  chart : S.PlanarPatch
  vertex : S.V → Option T.V
  injective : ∀ u v w, vertex u = some w → vertex v = some w → u = v
  domain : ∀ u, (∃ w, vertex u = some w) ↔
    ∃ t ∈ chart.Fpl, ∃ j, S.verts t j = u
  position : ∀ u w, vertex u = some w → chart.embed u = (ε : ℂ) * T.pos w
  face : {t // t ∈ chart.Fpl} ≃ {t // inPatch T ε x R t}
  oriented : ∀ t, ∃ k : Fin 3, ∀ j : Fin 3,
    vertex (S.verts t.val j) = some (T.triVerts (face t).val (j + k))



/-- Spherical version of the companion's oriented rim predicate. The equality
of directed edge sets uses all tags on the sphere, even outside the chart. -/
def sphereRim (S : FiniteSphericalTriangulation) (ω : S.V → Bool)
    (l : SphereLabel S) (P : List S.V) : Prop :=
  l ∈ S.labelsOf ω ∧ 3 ≤ P.length ∧ P.Nodup ∧ (∃ c, ∀ u ∈ P, ω u = c) ∧
    ∀ u v, taggedEdge S l u v ↔
      ∃ i : Fin P.length, P[i.val] = u ∧
        P[(i.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt i.isLt)) = v

/-- Both probability spaces carry independent fair spins. Each trial records
the fields at a single real test function and the event that a label is a
rim reaching the complement of the open ball of radius 4R. -/
structure Trial where
  Ω : Type
  [meas : MeasurableSpace Ω]
  law : Measure Ω
  Label : Type
  reaches : Ω → Label → Prop
  Q : Ω → Label → ℂ
  V : Ω → Label → ℂ

attribute [instance] Trial.meas

def plane (T : PeriodicTriangulation) (ε : ℝ) (x : ℂ) (R : ℝ) (f : ℂ → ℝ) : Trial :=
  let g : T.F → ℂ := fun t => (f ((ε : ℂ) * T.barycenter t) : ℂ)
  { Ω := T.V → Bool
    law := T.critMeasure
    Label := T.Label
    reaches := fun ω l => ∃ c P, T.IsRimOfLabel ω c l P ∧
      ∃ v ∈ P, 4 * R ≤ ‖(ε : ℂ) * T.pos v - x‖
    Q := fun ω l => (ε : ℂ) * T.QfieldInf g ω l
    V := fun ω l => (ε : ℂ) * T.VfieldInf g ω l }

def sphere {T : PeriodicTriangulation} {ε : ℝ} {x : ℂ} {R : ℝ}
    (S : FiniteSphericalTriangulation) (A : Agreement T ε x R S) (f : ℂ → ℝ) : Trial :=
  let g : S.F → ℂ := fun t => (f (triBarycenter (fun j => A.chart.embed (S.verts t j))) : ℂ)
  { Ω := S.V → Bool
    law := Measure.pi (fun _ => bernoulliMeasure true false PeriodicTriangulation.halfParam)
    Label := SphereLabel S
    reaches := fun ω l => ∃ P, sphereRim S ω l P ∧
      ∃ v ∈ P, ¬ ∃ w, A.vertex v = some w ∧ ‖(ε : ℂ) * T.pos w - x‖ < 4 * R
    Q := S.Qfield A.chart g
    V := S.Vfield A.chart g }

/-- No choices of fields or laws other than the two constructions above. -/
def IsBulk (T : PeriodicTriangulation) (ε : ℝ) (x : ℂ) (R : ℝ) (f : ℂ → ℝ)
    (D : Trial) : Prop :=
  D = plane T ε x R f ∨
  ∃ (S : FiniteSphericalTriangulation) (A : Agreement T ε x R S), D = sphere S A f

open scoped ContDiff in
def IsTest (x : ℂ) (R : ℝ) (f : ℂ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Metric.ball x R

def Microscopic (ε : ℕ → ℝ) : Prop :=
  (∀ n, 0 < ε n) ∧ Antitone ε ∧ Tendsto ε atTop (nhds 0)

/-- The event that the maximum exceeds ξ, expressed without a supremum or
a choice of a maximizing rim. If there are no such rims the event is empty. -/
def Trial.failure (D : Trial) (a b : ℂ) (ξ : ℝ) : Set D.Ω :=
  {ω | ∃ l, D.reaches ω l ∧ ξ < ‖D.Q ω l - a * D.V ω l - b * conj (D.V ω l)‖}

/-- Simultaneous for all completions, including ones varying with the mesh. -/
def Transports (T : PeriodicTriangulation) (ε : ℕ → ℝ) (a b : ℂ) : Prop :=
  ∀ (x : ℂ) (R : ℝ), 0 < R → ∀ f, IsTest x R f →
    ∀ ξ : ℝ, 0 < ξ → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in atTop, ∀ D, IsBulk T (ε n) x R f D →
        D.law (D.failure a b ξ) ≤ ENNReal.ofReal δ


/-- Theorem 3.9. The subsequence and both coefficients precede all
quantification over patches, completions, real tests and error thresholds. -/
def BulkTransportStatement (T : PeriodicTriangulation) : Prop :=
  VertexCovered T → ∀ ε, Microscopic ε → ∃ (φ : ℕ → ℕ) (a b : ℂ),
    StrictMono φ ∧ Transports T (ε ∘ φ) a b

end

end BulkTransport
