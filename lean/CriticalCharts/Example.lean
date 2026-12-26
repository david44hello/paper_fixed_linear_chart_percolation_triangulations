module
public import CriticalCharts.Scaling
public import BulkTransport.Example

@[expose] public section

/-! # Triangular-lattice witness for the rotation and zero-excess cases
Version 1. Check the geometric hypotheses and compute the actual energy. -/

open PercolationRSW BulkTransport Filter
open scoped Topology ComplexConjugate Classical

namespace CriticalCharts
noncomputable section

private lemma sixth : hexV2 = 1 + omega3 := by
  apply Complex.ext <;> norm_num [hexV2, omega3]

private lemma rootRelation : omega3 ^ 2 + omega3 + 1 = 0 := by
  rw [omega3_sq]
  apply Complex.ext <;> norm_num [omega3]

private lemma third : IsPrimitiveRoot omega3 3 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) omega3_cube
  intro n hn hn'
  interval_cases n <;> intro h
  · have := congrArg Complex.re h
    norm_num [omega3_re] at this
  · rw [omega3_sq] at h
    have := congrArg Complex.re h
    norm_num [omega3_re] at this

private def turn : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (-p.1 - p.2, p.1)
  invFun p := (p.2, -p.1 - p.2)
  left_inv := by rintro ⟨i,j⟩; simp
  right_inv := by rintro ⟨i,j⟩; simp; omega

theorem reference_rotates : rotates reference 0 omega3 3 := by
  refine ⟨Or.inl rfl, third, turn, ?_, ?_⟩
  · change ∀ v, hexPos (turn v) = 0 + omega3 * (hexPos v - 0)
    rintro ⟨i,j⟩
    simp [turn, hexPos, sixth]
    linear_combination -(j : ℂ) * rootRelation
  · change ∀ v w, hexAdj (turn v) (turn w) ↔ hexAdj v w
    rintro ⟨i,j⟩ ⟨k,l⟩
    simp only [hexAdj, turn, Equiv.coe_fn_mk]
    omega

theorem reference_q (t : reference.F) : qCoeff (reference.triPos t) = 0 := by
  change qCoeff (hexPos ∘ hexTriVerts t) = 0
  rcases t with ⟨⟨i,j⟩,d⟩
  cases d <;> norm_num [qCoeff, clockwiseSide, hexTriVerts, hexPos, sixth, ← omega3_sq]
  all_goals ring

theorem reference_energy (μ : ℂ) : excess reference μ = ‖μ‖^2 * Real.sqrt 3 := by
  have hq : reference.Aq = 0 := by simp [PeriodicTriangulation.Aq, reference_q]
  have hp := reference.Ap_sub_Aq
  rw [hq, sub_zero] at hp
  have hpq : reference.Apq = 0 := by simp [PeriodicTriangulation.Apq, reference_q]
  have hzero (ω : reference.V → Bool) (l : reference.Label) :
      reference.QfieldInf (fun _ => 1) ω l = 0 := by
    simp [PeriodicTriangulation.QfieldInf, reference_q]
  simp [excess, hp, hq, hpq, theta, theta₂, hzero]

theorem reference_witness : VertexCovered reference ∧ rotates reference 0 omega3 3 ∧
    Microscopic (fun n => 1 / ((n : ℝ) + 1)) ∧ normalized reference 0 = 0 ∧
    0 < excess reference (1 / 2) := by
  refine ⟨fun v => ⟨(v, false), 0, rfl⟩, reference_rotates,
    ⟨fun n => by positivity, ?_, tendsto_one_div_add_atTop_nhds_zero_nat⟩, ?_, ?_⟩
  · intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  · simp [normalized, reference_energy]
  · rw [reference_energy]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (by norm_num))) (by positivity)

end
end CriticalCharts
