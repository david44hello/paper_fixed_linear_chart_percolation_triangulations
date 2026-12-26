module

public import BulkTransport.Defs
public import PercolationRSW.Examples
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace BulkTransport

open PercolationRSW

/-- The full-plane hypotheses allow a strictly positive test at the origin
and the actual triangular lattice at every spacing 1/(n+1). -/
theorem planeExample :
    ∃ (T : PeriodicTriangulation) (ε : ℕ → ℝ) (f : ℂ → ℝ),
      VertexCovered T ∧ Microscopic ε ∧ IsTest 0 3 f ∧ f 0 = 1 ∧
      ∀ n, IsBulk T (ε n) 0 3 f (plane T (ε n) 0 3 f) := by
  let g : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
  refine ⟨regularTriangularLattice, fun n => 1 / ((n : ℝ) + 1), g,
    (fun v => ⟨(v, false), 0, rfl⟩),
    ⟨fun _ => by positivity, ?_, tendsto_one_div_add_atTop_nhds_zero_nat⟩,
    ⟨g.contDiff, g.hasCompactSupport, ?_⟩, ?_, fun _ => Or.inl rfl⟩
  · intro m n h
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
  · rw [g.tsupport_eq]
    exact Metric.closedBall_subset_ball (show (2 : ℝ) < 3 by norm_num)
  · exact g.one_of_mem_closedBall (Metric.mem_closedBall_self g.rIn_pos.le)

end BulkTransport
