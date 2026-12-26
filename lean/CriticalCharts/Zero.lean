module
public import CriticalCharts.Scaling

@[expose] public section

/-! # Collapse of the microscopic disk and the fixed-chart limit
Version 1. The compact chart family is an explicit premise. -/

open Filter BulkTransport PercolationRSW
open scoped ComplexConjugate Topology

namespace CriticalCharts
noncomputable section

theorem denom_ne {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    1 - z * conj w ≠ 0 := by
  have h : ‖z * conj w‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hw.le) hz
  intro hzero
  rw [← sub_eq_zero.mp hzero, norm_one] at h
  exact (lt_irrefl _ h)

theorem relative_eq_zero_iff {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1) :
    relative w z = 0 ↔ z = w := by
  rw [relative, div_eq_zero_iff, or_iff_left (denom_ne hw hz), sub_eq_zero]

variable {T : PeriodicTriangulation}

/-- If the stationary excess is zero, the entire allowed disk consists of
the canonical parameter. -/
theorem disk_singleton {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ < 1)
    (hzero : normalized T w = 0) (hd : ‖relative w z‖ ≤ diskRadius T w) : z = w := by
  apply (relative_eq_zero_iff hw hz).mp
  apply norm_le_zero_iff.mp
  simpa [diskRadius, hzero] using hd

/-- Corollary 2.14, first assertion, including the three marginal limits of
Theorem 3.1. No selection of a further subsequence is needed. -/
theorem zero_of_charts (h : Charts T) : ZeroStatement T := by
  intro w hw hzero
  obtain ⟨w', K, μ, hw', _, hK, hm, _, hc⟩ := h
  have e : w' = w := hw.2.2.1 w' hw'.1 hw'.2.1
  subst w'
  refine ⟨hw.1, ?_⟩
  intro ε he
  have heq : μ ∘ ε = fun _ => w := by
    funext n
    obtain ⟨_, hz, hd⟩ := hK _ (hm (ε n) (he.1 n))
    exact disk_singleton hw.1 hz hzero hd
  have hlim := hc ε he w (by rw [heq]; exact tendsto_const_nhds)
  rwa [heq] at hlim

end
end CriticalCharts
