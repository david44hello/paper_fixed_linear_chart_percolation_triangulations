-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.TangentDisk
public import FixedChart.Count

@[expose] public section

/-! # The clipped half-annulus and the two published crossing inputs
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Collar
open SimpleGraph
variable (T : PeriodicTriangulation)

/-- No vertices or points of tangency on the clipping circle. -/
def regular (r : ℝ) : Prop :=
  (∀ v : T.V, ‖T.pos v‖ ≠ r) ∧
  (∀ u v : T.V, T.G.Adj u v →
    (⨅ z : ↥(closedSeg (T.pos u) (T.pos v)), ‖z.val‖) ≠ r)

/-- A vertex path remaining between the two generic circles. The edges
to the two new leaves have retained endpoints a and b. For a chord
penetrating the inner circle twice, the two directed ends are distinct. -/
structure Strip (n : ℂ) (r s : ℝ) where
  a : T.V
  b : T.V
  path : T.G.Walk a b
  left : T.V
  right : T.V
  inside : ∀ v ∈ path.support, positive T n v ∧ r < ‖T.pos v‖ ∧ ‖T.pos v‖ < s
  safe : ∀ v w, Count.UsesStep path.support v w → ¬ dips T r v w
  enter : T.G.Adj a left ∧ positive T n left ∧ dips T r a left
  leave : T.G.Adj b right ∧ positive T n right ∧ s < ‖T.pos right‖
  contact : ℂ
  contact_mem : contact ∈ openSeg (T.pos b) (T.pos right)
  contact_norm : ‖contact‖ = s

variable {T}
def Strip.port {n : ℂ} {r s : ℝ} (w : Strip T n r s) (b : Bool) : Port T :=
  if b then (true,w.b,w.right) else (false,w.a,w.left)

def separate {n : ℂ} {r s : ℝ} (w : Fin 3 → Strip T n r s) :=
  Pairwise (fun i j => Disjoint {v | v ∈ (w i).path.support} {v | v ∈ (w j).path.support})

def ordered {n : ℂ} {r s : ℝ} (w : Fin 3 → Strip T n r s) :=
  Monotone (fun i => abscissa n (w i).contact)

def cutEvent (T : PeriodicTriangulation) (n : ℂ) (r s : ℝ) (word : Fin 3 → Bool) :
    Set ((T.V → Bool) × (Port T → Bool)) :=
  {ω | ∃ w : Fin 3 → Strip T n r s, separate w ∧ ordered w ∧
    (∀ i, ∀ v ∈ (w i).path.support, ω.1 v = word i) ∧
    (∀ i b, ω.2 ((w i).port b) = word i)}

/-- I, Lemma 2.21 specialized to the rectangle obtained by intersecting
the half-plane with an annulus. Isolated edge portions joining the same
end may be omitted. Only finitely many vertex and port colors occur. -/
def OrderedColors (T : PeriodicTriangulation) : Prop :=
  ∀ n : ℂ, ‖n‖ = 1 → ∀ r s : ℝ, 0 < r → r + 4*T.dMax < s →
    regular T r → regular T s → ∀ w,
    (T.critMeasure.prod (freshColors (Port T))).real (cutEvent T n r s w) =
      (T.critMeasure.prod (freshColors (Port T))).real (cutEvent T n r s word3BWB)

def alternating (T : PeriodicTriangulation) (n : ℂ) (r s : ℝ) : Set (T.V → Bool) :=
  {ω | ∃ w : Fin 3 → Arm T n r s,
    Pairwise (fun i j => Disjoint {v | v ∈ (w i).path.support} {v | v ∈ (w j).path.support}) ∧
    Monotone (fun i => abscissa n (w i).contact) ∧
    ∀ i, ∀ v ∈ (w i).path.support, ω v = word3BWB i}

/-- The alternating half-plane upper bound of I, Proposition 2.17,
with geometric order at the outer boundary and center zero. -/
def AlternatingBound (T : PeriodicTriangulation) : Prop :=
  ∃ C L : ℝ, 0 < C ∧ 0 < L ∧ ∀ n : ℂ, ‖n‖ = 1 →
    ∀ r s : ℝ, L ≤ r → r + 2*T.dMax < s →
      T.critMeasure.real (alternating T n r s) ≤ C * (r/s)^2

end Collar

end
end FixedChart
