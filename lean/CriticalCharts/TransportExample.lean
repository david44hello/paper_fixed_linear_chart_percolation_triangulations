module
public import CriticalCharts.Example
public import CriticalCharts.Disk

@[expose] public section

/-! # Both transport settings for the regular lattice
Version 1. Verify the coefficient pair on every admissible spherical
patch, even when each triangle is numbered independently. -/

open BulkTransport Filter PercolationRSW MeasureTheory
open scoped Topology ComplexConjugate Classical

namespace CriticalCharts
noncomputable section

theorem translate_q (X : Fin 3 → ℂ) (s : ℂ) (k : Fin 3) :
    qCoeff (fun j => s * X (j + k)) = s * (conj omega3 ^ k.val) * qCoeff X := by
  have hc : conj omega3 ^ 2 = omega3 := by
    rw [← map_pow, omega3_sq, Complex.conj_conj]
  have hu : conj omega3 * omega3 = 1 := by
    rw [mul_comm, Complex.mul_conj, omega3_normSq]; simp
  fin_cases k
  · norm_num [qCoeff, clockwiseSide]
    ring
  · norm_num [qCoeff, clockwiseSide]
    linear_combination s * ((X 0 - X 2) * hu + (X 1 - X 0) * hc) / 3
  · norm_num [qCoeff, clockwiseSide, hc]
    linear_combination s * ((X 1 - X 0) * hu + (X 0 - X 2) * omega3_sq) / 3

private theorem sphere_q {ε : ℝ} {x : ℂ} {R : ℝ} {S : FiniteSphericalTriangulation}
    (A : Agreement reference ε x R S) (t : S.F) (ht : t ∈ A.chart.Fpl) :
    qCoeff (fun j => A.chart.embed (S.verts t j)) = 0 := by
  obtain ⟨k, hk⟩ := A.oriented ⟨t,ht⟩
  let t' := (A.face ⟨t,ht⟩).val
  have hor : (fun j => A.chart.embed (S.verts t j)) =
      fun j => (ε : ℂ) * reference.triPos t' (j + k) :=
    funext fun j => A.position _ _ (hk j)
  rw [hor, translate_q, reference_q, mul_zero]

theorem reference_trial {ε : ℝ} {x : ℂ} {R : ℝ} {f : ℂ → ℝ} {D : Trial}
    (h : IsBulk reference ε x R f D) : ∀ ω l, D.Q ω l = 0 := by
  rcases h with rfl | ⟨S,A,rfl⟩
  · intro ω l
    simp [plane, PeriodicTriangulation.QfieldInf, reference_q]
  · intro ω l
    unfold sphere
    simp only [FiniteSphericalTriangulation.Qfield]
    exact Finset.sum_eq_zero fun t ht => by rw [sphere_q A t ht, mul_zero, zero_mul]

theorem reference_transport (ε : ℕ → ℝ) : Transports reference ε 0 0 := by
  intro x R _ f _ ξ hξ δ _
  filter_upwards with n D h
  have hempty : D.failure 0 0 ξ = ∅ := by
    ext ω
    simp [Trial.failure, reference_trial h, not_lt.mpr hξ.le]
  rw [hempty, measure_empty]
  exact bot_le

theorem reference_bulk : BulkTransportStatement reference := by
  intro _ ε _
  exact ⟨id, 0, 0, strictMono_id, reference_transport _⟩

theorem reference_canonical : Canonical reference 0 := by
  obtain ⟨w,hw⟩ := canonical_exists (T := reference) (fun z => by
    rw [reference_energy]; positivity)
  have : w = 0 := by
    by_contra hne
    have h := hw.2.2.2 0 (by simp) (Ne.symm hne)
    rw [reference_witness.2.2.2.1] at h
    exact h.not_ge (div_nonneg (by rw [reference_energy]; positivity) (inside_sq hw.1).le)
  rwa [← this]

end
end CriticalCharts
