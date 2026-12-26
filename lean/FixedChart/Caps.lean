-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Sphere
public import FixedChart.Condition
public import FixedChart.Arcs
public import FixedChart.Good
public import FixedChart.Failures

@[expose] public section

/-! # A cap representation on supported faces and its energy consequence
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open RingCount
variable {T : PeriodicTriangulation} {p : Patch T} {ω η : T.V → Bool} {m : ℕ}

namespace Cap
variable (D : Cap p)

def spins (ω : T.V → Bool) := prescribe (T := T) D.retained D.vertex D.color ω
def total (ω : T.V → Bool) := capEnergy D.sphere D.patch D.coeff (D.spins ω)
def tag (ω : T.V → Bool) (l : SphereLabel D.sphere) (t : ↥p.w.support) :=
  D.sphere.Zval (D.spins ω) l.1 (l.2 : Set (D.sphere.F × Fin 3)) (D.face t).val

theorem mean_total :
    Integrable D.total T.critMeasure ∧ (∫ ω, D.total ω ∂T.critMeasure) ≤ 3 * budget p := by
  obtain ⟨hi,h⟩ := prescribed_le (T := T) D.retained D.vertex D.color
    (capEnergy D.sphere D.patch D.coeff) (cap_nonneg D.sphere D.patch D.coeff)
  refine ⟨hi,h.trans ?_⟩
  have hb := cap_bessel D.sphere D.patch D.coeff
  rw [D.keep_budget] at hb
  exact le_of_eq ((congrArg (fun a : ℝ => 4 * a) hb).trans (by ring))

theorem portion (ω : T.V → Bool) (l : SphereLabel D.sphere)
    (hl : l ∈ D.sphere.labelsOf (D.spins ω)) :
    ‖∑ t : ↥p.w.support, p.w t * conj (D.tag ω l t)‖ ^ 2 ≤ D.total ω := by
  have he : (∑ t : ↥p.w.support, p.w t * conj (D.tag ω l t)) =
      capSum D.sphere D.patch D.coeff (D.spins ω) l := by
    rw [capSum, ← Finset.sum_attach D.patch.Fpl]
    exact Finset.sum_equiv D.face (by simp) (fun i _ => by rw [keep_coeff]; rfl)
  rw [he]
  exact cap_term _ _ _ _ _ hl
end Cap

/-- A finite family of oriented excursions. The paths give a bound on
the number of summands independently of the particular extension. -/
structure Visits (p : Patch T) (η : T.V → Bool) (k : ℕ) where
  a : Fin k → T.V
  b : Fin k → T.V
  walk : ∀ i, T.G.Walk (a i) (b i)
  color : Fin k → Bool
  label : Fin k → T.Label
  mono : ∀ i, ∀ v ∈ (walk i).support, η v = color i
  near : ∀ i, ∃ v ∈ (walk i).support, ‖T.pos v - p.x‖ < 35*p.R/100
  far : ∀ i, ∃ v ∈ (walk i).support, 91*p.R/100 < ‖T.pos v - p.x‖
  last : ∀ i, b i ∉ ring p
  unique : ∀ i j u v, Count.UsesStep (walk i).support u v →
    Count.UsesStep (walk j).support u v → i = j

/-- On a good sample, all tags on the original support are the disjoint
pieces recovered from the chosen spherical rims. No bound on energy
or on the number of pieces is part of this predicate. -/
def Recovery (p : Patch T) (D : Fin m → Cap p) (ω : T.V → Bool) : Prop :=
  ∀ η, Extends p ω η → ∀ s : Finset T.Label, (∀ l ∈ s, Leaves p η l) →
    ∃ (k : ℕ) (V : Visits p η k) (σ : Fin k → Fin m)
      (L : ∀ i, SphereLabel (D (σ i)).sphere),
      (∀ i, L i ∈ (D (σ i)).sphere.labelsOf ((D (σ i)).spins ω)) ∧
      ∀ l ∈ s, ∀ t : ↥p.w.support, T.Zval η l t =
        ∑ i ∈ Finset.univ with V.label i = l, (D (σ i)).tag ω (L i) t

theorem represents_of_recovery (hc : VertexCovered T) {Δ : ℕ} {slot : T.V → T.V → Fin Δ}
    (hinj : ∀ v u w, T.G.Adj v u → T.G.Adj v w → slot v u = slot v w → u = w)
    {K : ℕ} {D : Fin m → Cap p} (h : Recovery p D ω) (hn : count Δ p ω ≤ K) :
    Represents p K (fun i => (D i).total) ω := by
  intro ξ he s hs
  obtain ⟨k,V,σ,L,hL,hZ⟩ := h ξ he s hs
  have hk := charge_arcs_of_visits hc hinj he V.color V.walk V.mono V.near V.far V.last V.unique
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at hk
  refine ⟨k,hk.trans hn,σ,V.label,
    fun i => ∑ t : ↥p.w.support, p.w t * conj ((D (σ i)).tag ω (L i) t),
    fun i => (D (σ i)).portion ω _ (hL i),?_⟩
  intro l hl
  rw [weighted, ← Finset.sum_attach p.w.support, Finset.sum_comm (s := Finset.univ.filter _)]
  apply Finset.sum_congr (by simp)
  intro t _
  rw [hZ l hl t,map_sum,Finset.mul_sum]

/-- Uniform cap-list goal for Lemma 3.2 together with the deterministic
subdivision of the boundary. -/
def TwoFans (T : PeriodicTriangulation) : Prop :=
  ∀ δ h : ℝ, 0 < δ → δ < h/200 → h < 1/1000 →
    ∃ (M : ℕ) (R : ℝ), 0 < R ∧ ∀ p : Patch T, p.d = T.dMax → R < p.R →
      ∃ n : ℕ, n ≤ M ∧ ∃ D : Fin n → Cap p, ∀ ω, ω ∉ Collar.bad p δ h → Recovery p D ω

end
end FixedChart
