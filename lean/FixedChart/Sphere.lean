-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Defs

@[expose] public section

/-! # Orthogonality for arbitrary deterministic weights on a spherical cap
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

variable (S : FiniteSphericalTriangulation)

def capSum (P : S.PlanarPatch) (b : S.F → ℂ) (ω : S.V → Bool)
    (l : SphereLabel S) : ℂ :=
  ∑ t ∈ P.Fpl, b t * conj (S.Zval ω l.1 (l.2 : Set (S.F × Fin 3)) t)

def capEnergy (P : S.PlanarPatch) (b : S.F → ℂ) (ω : S.V → Bool) : ℝ :=
  ∑ l ∈ S.labelsOf ω, ‖capSum S P b ω l‖ ^ 2

theorem cap_nonneg (P : S.PlanarPatch) (b : S.F → ℂ) (ω : S.V → Bool) :
    0 ≤ capEnergy S P b ω := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem cap_term (P : S.PlanarPatch) (b : S.F → ℂ) (ω : S.V → Bool)
    (l : SphereLabel S) (hl : l ∈ S.labelsOf ω) :
    ‖capSum S P b ω l‖^2 ≤ capEnergy S P b ω :=
  Finset.single_le_sum (f := fun j => ‖capSum S P b ω j‖ ^ 2) (fun _ _ => sq_nonneg _) hl

/-- Equation (2.1) with arbitrary complex weights, including faces on
which one of the two displacement coefficients vanishes. -/
theorem cap_bessel (P : S.PlanarPatch) (b : S.F → ℂ) :
    (1 / (2 ^ Fintype.card S.V : ℝ)) * ∑ ω, capEnergy S P b ω =
      (3/4 : ℝ) * ∑ t ∈ P.Fpl, ‖b t‖ ^ 2 := by
  have h := congrArg Complex.re (finite_bessel_bilinear S P (fun t => conj (b t)) b)
  have lhs : ((((1 / (2 ^ Fintype.card S.V : ℝ) : ℝ) : ℂ) *
      ∑ ω : S.V → Bool, ∑ l ∈ S.labelsOf ω,
        (∑ t ∈ P.Fpl, conj (b t) * S.Zval ω l.1 (l.2 : Set (S.F × Fin 3)) t) *
        capSum S P b ω l).re) =
      (1 / (2 ^ Fintype.card S.V : ℝ)) * ∑ ω, capEnergy S P b ω := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hc : (∑ t ∈ P.Fpl, conj (b t) * S.Zval ω l.1 (l.2 : Set (S.F × Fin 3)) t) =
        conj (capSum S P b ω l) := by
      rw [capSum, map_sum]
      exact Finset.sum_congr rfl fun t _ => by simp only [map_mul, Complex.conj_conj]
    rw [hc, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have rhs : (((3 / 4 : ℂ) * ∑ t ∈ P.Fpl, conj (b t) * b t).re) =
      (3/4 : ℝ) * ∑ t ∈ P.Fpl, ‖b t‖ ^ 2 := by
    rw [show (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) by norm_num,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  exact lhs.symm.trans (h.trans rhs)

/-- A cap retains a vertex set of the plane and has exactly two new hubs.
The supported faces keep their cyclic numbering. -/
structure Cap {T : PeriodicTriangulation} (p : Patch T) where
  sphere : FiniteSphericalTriangulation
  retained : Finset T.V
  vertex : sphere.V ≃ (↥retained ⊕ Bool)
  color : Bool
  patch : sphere.PlanarPatch
  face : ↥p.w.support ≃ ↥patch.Fpl
  same : ∀ t j, ∃ v : ↥retained, v.val = T.triVerts t.val j ∧
    vertex (sphere.verts (face t).val j) = Sum.inl v

namespace Cap
variable {T : PeriodicTriangulation} {p : Patch T} (D : Cap p)

def coeff (t : D.sphere.F) : ℂ :=
  if ht : t ∈ D.patch.Fpl then p.w (D.face.symm ⟨t,ht⟩).val else 0

theorem keep_coeff (t : ↥p.w.support) : D.coeff (D.face t).val = p.w t.val := by
  simp [coeff]

theorem keep_budget : (∑ t ∈ D.patch.Fpl, ‖D.coeff t‖ ^ 2) = budget p := by
  unfold budget
  rw [← Finset.sum_attach, ← Finset.sum_attach p.w.support]
  exact (Finset.sum_equiv D.face.symm (by simp) (by intro t _; simp [coeff]))

end Cap

end
end FixedChart
