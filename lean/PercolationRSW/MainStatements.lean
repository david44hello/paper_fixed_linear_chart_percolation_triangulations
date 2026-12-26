module
public import PercolationRSW.FiniteBessel
public import PercolationRSW.PlanarGeometry

@[expose] public section

/-! # Plane rim and Bessel statements and one-arm consequences of RSW
Version 1. Adapted from the first companion. Only the results used below are retained. -/
namespace PercolationRSW
open scoped BigOperators ComplexConjugate Classical
open MeasureTheory ProbabilityTheory

def ComponentRimsStatement (T : PeriodicTriangulation) : Prop :=
  (∀ (ω : T.V → Bool) (lam : T.Label), T.IsActiveLabel ω lam →
    ((∃ t : T.F, ¬ T.vertexOnDualSet lam.1 t ∧ ∃ j : Fin 3, (t, j) ∈ lam.2) →
      ∃ (c : Bool) (P : List T.V), T.IsRimOfLabel ω c lam P ∧
        ∀ (c' : Bool) (P' : List T.V), T.IsRimOfLabel ω c' lam P' → c' = c ∧ P.IsRotated P') ∧
    (∀ (c : Bool) (P : List T.V), T.IsRimOfLabel ω c lam P →
      (∀ (i₁ i₂ : Fin P.length) (t₁ t₂ : T.F) (j₁ j₂ : Fin 3),
        T.triVerts t₁ (j₁ + 2) = P[i₁.val] →
        T.triVerts t₁ (j₁ + 1) = P[(i₁.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i₁.isLt)) →
        T.triVerts t₂ (j₂ + 2) = P[i₂.val] →
        T.triVerts t₂ (j₂ + 1) = P[(i₂.val + 1) % P.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i₂.isLt)) →
        ∃ w : T.G.Walk (T.triVerts t₁ j₁) (T.triVerts t₂ j₂), ∀ z ∈ w.support, ω z = !c) ∧
      T.VfieldInf (fun _ => 1) ω lam = 0) ∧
    T.VfieldInf (fun _ => 1) ω lam = 0) ∧
  (∀ (ω : T.V → Bool) (c₁ c₂ : Bool) (P : List T.V) (lam₁ lam₂ : T.Label),
    T.IsRimOfLabel ω c₁ lam₁ P → T.IsRimOfLabel ω c₂ lam₂ P → lam₁ = lam₂)

def OneArmDecayStatement (T : PeriodicTriangulation) : Prop :=
  ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 < C ∧
    ∀ (c : Bool) {r R : ℝ}, 1 ≤ r → r ≤ R →
      alphaArm T PeriodicTriangulation.halfParam (fun _ : Fin 1 => c) r R ≤
        C * (r / R) ^ c₁

def InfiniteVolumeBesselStatement (T : PeriodicTriangulation) : Prop :=
  (∀ t u : T.F,
    ∫ ω, (∑' lam : T.Label, T.Zval ω lam t * starRingEnd ℂ (T.Zval ω lam u)) ∂T.critMeasure =
      if t = u then (3 / 4 : ℂ) else 0) ∧
  (∀ g h : T.F → ℂ, Summable (fun t => ‖g t‖ ^ 2) → Summable (fun t => ‖h t‖ ^ 2) →
    (∫ ω, (∑' lam : T.Label, ‖T.UfieldInf g ω lam‖ ^ 2) ∂T.critMeasure =
      (3 / 4 : ℝ) * ∑' t : T.F, ‖g t * pCoeff (T.triPos t)‖ ^ 2) ∧
    (∫ ω, (∑' lam : T.Label, ‖T.QfieldInf g ω lam‖ ^ 2) ∂T.critMeasure =
      (3 / 4 : ℝ) * ∑' t : T.F, ‖g t * qCoeff (T.triPos t)‖ ^ 2) ∧
    (∫ ω, (∑' lam : T.Label, T.UfieldInf g ω lam * T.QfieldInf h ω lam) ∂T.critMeasure =
      (3 / 4 : ℂ) * ∑' t : T.F, g t * h t * pCoeff (T.triPos t) * qCoeff (T.triPos t)) ∧
    (∫ ω, (∑' lam : T.Label, ‖T.VfieldInf g ω lam‖ ^ 2) ∂T.critMeasure ≤
      (3 / 2 : ℝ) * ∑' t : T.F, ‖g t‖ ^ 2 *
        (‖pCoeff (T.triPos t)‖ ^ 2 + ‖qCoeff (T.triPos t)‖ ^ 2))) ∧
  (∀ᵐ ω ∂T.critMeasure, ∀ lam : T.Label, T.IsActiveLabel ω lam →
    T.VfieldInf (fun _ => 1) ω lam = 0)

theorem thm_prop_2_14_part1_one_arm_decay (T : PeriodicTriangulation)
    (hRSW : AllScalesRSWStatement T) :
    OneArmDecayStatement T := by
  rcases hRSW with ⟨_, r₀, c_circ, _, hr₀, _, hc0, hc1, hcirc⟩
  let r_cut : ℝ := max 1 (3 * r₀ 7)
  exact one_arm_decay_from_annulus_circuits T hc0 hc1 (le_max_left _ _)
    (fun b x r hr => hcirc b x r (le_trans (le_max_right _ _) hr))


theorem thm_prop_2_14_part1_as_finite_clusters (T : PeriodicTriangulation)
    (hRSW : AllScalesRSWStatement T) :
    T.critMeasure {ω : T.V → Bool | ∃ (v : T.V) (c : Bool),
      ∀ R : ℕ, ∃ (w : T.V) (walk : T.G.Walk v w),
        (∀ z ∈ walk.support, ω z = c) ∧ (R : ℝ) ≤ ‖T.pos w - T.pos v‖} = 0 := by
  obtain ⟨c₁, C, hc₁, hC, h1⟩ := thm_prop_2_14_part1_one_arm_decay T hRSW
  exact as_no_infinite_cluster_of_one_arm T hc₁ hC h1
end PercolationRSW
