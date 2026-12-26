module
public import CriticalCharts.Support
public import CriticalCharts.Cell
public import CriticalCharts.SupportBox
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

/-! # Measurability of full-plane labels
Version 1. Each fixed active-label event is a finite circuit test.
The unrestricted component type is handled by countable support. -/

open MeasureTheory PercolationRSW BulkTransport Set
open scoped Topology Classical ComplexConjugate

namespace CriticalCharts
noncomputable section

variable (T : PeriodicTriangulation)

theorem occupied_measurable (e : Sym2 T.F) :
    MeasurableSet {ω | e ∈ T.occupiedDualEdges ω} := by
  change MeasurableSet {ω : T.V → Bool | ∃ d : T.F × Fin 3,
    T.dualEdgeOfSpoke d = e ∧ ω (T.triVerts d.1 (d.2+1)) ≠ ω (T.triVerts d.1 (d.2+2))}
  rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro d
  by_cases h : T.dualEdgeOfSpoke d = e
  · simp only [h, true_and]
    have hmeas (v : T.V) : Measurable (fun ω : T.V → Bool => ω v) := measurable_pi_apply _
    exact (measurableSet_eq_fun (hmeas (T.triVerts d.1 (d.2+1)))
      (hmeas (T.triVerts d.1 (d.2+2)))).compl
  · simp [h]

theorem active_measurable (l : T.Label) :
    MeasurableSet {ω | T.IsActiveLabel ω l} := by
  by_cases h : ∃ ω, T.IsActiveLabel ω l
  · obtain ⟨ω,hω⟩ := h
    have he : {ξ | T.IsActiveLabel ξ l} = ⋂ e ∈ l.1, {ξ | e ∈ T.occupiedDualEdges ξ} := by
      ext ξ
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun hh => hh.2.1, fun hh => ⟨hω.1,hh,hω.2.2⟩⟩
    rw [he]
    exact MeasurableSet.biInter l.1.countable_toSet fun e _ => occupied_measurable T e
  · push Not at h
    simp [h]

theorem inactive_fields (ω : T.V → Bool) (l : T.Label) (h : ¬ T.IsActiveLabel ω l)
    (g : T.F → ℂ) : T.UfieldInf g ω l = 0 ∧ T.QfieldInf g ω l = 0 := by
  simp [PeriodicTriangulation.UfieldInf, PeriodicTriangulation.QfieldInf,
    PeriodicTriangulation.Zval, h]

theorem active_fields (ω ξ : T.V → Bool) (l : T.Label) (h : T.IsActiveLabel ω l)
    (h' : T.IsActiveLabel ξ l) (g : T.F → ℂ) :
    T.UfieldInf g ω l = T.UfieldInf g ξ l ∧ T.QfieldInf g ω l = T.QfieldInf g ξ l := by
  have hz : T.Zval ω l = T.Zval ξ l := by
    funext t
    simp [PeriodicTriangulation.Zval, h, h']
  simp only [PeriodicTriangulation.UfieldInf, PeriodicTriangulation.QfieldInf, hz, and_self]

theorem test_support {x : ℂ} {R : ℝ} {f : ℂ → ℝ} (hr : 0 < R) (hf : IsTest x R f)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ s : Finset T.F, ∀ t ∉ s, (f ((ε : ℂ) * T.barycenter t) : ℂ) = 0 := by
  obtain ⟨_,_,hbox⟩ := patch_box T x hr
  obtain ⟨s,_,hs⟩ := hbox ε hε hε'
  refine ⟨s, fun t ht => ?_⟩
  rw [Complex.ofReal_eq_zero]
  by_contra hn
  have hz := hf.2.2 (subset_tsupport f hn)
  exact ht (hs t (bary_patch ((Metric.ball_subset_ball (by linarith : R ≤ 6 * R)) hz)))

section Weighted
variable {E : Type} [MeasurableSpace E]

/-- A deterministic function of a fixed label's two fields is measurable
even without regularity of the function. Only the active bit is random. -/
theorem atom_measurable (g : T.F → ℂ) (l : T.Label) (G : ℂ → ℂ → E) :
    Measurable (fun ω => G (T.UfieldInf g ω l) (T.QfieldInf g ω l)) := by
  by_cases h : ∃ ω, T.IsActiveLabel ω l
  · obtain ⟨ξ,hξ⟩ := h
    have he : (fun ω => G (T.UfieldInf g ω l) (T.QfieldInf g ω l)) =
        fun ω => if T.IsActiveLabel ω l then G (T.UfieldInf g ξ l) (T.QfieldInf g ξ l)
          else G 0 0 := by
      funext ω
      by_cases ha : T.IsActiveLabel ω l
      · rw [ite_eq_left ha, (active_fields T ω ξ l ha hξ g).1,
          (active_fields T ω ξ l ha hξ g).2]
      · rw [ite_eq_right ha,(inactive_fields T ω l ha g).1,(inactive_fields T ω l ha g).2]
    rw [he]
    exact Measurable.ite (active_measurable T l) measurable_const measurable_const
  · push Not at h
    have he : (fun ω => G (T.UfieldInf g ω l) (T.QfieldInf g ω l)) =
        fun _ => G 0 0 := by
      funext ω
      rw [(inactive_fields T ω l (h ω) g).1,(inactive_fields T ω l (h ω) g).2]
    rw [he]
    exact measurable_const

variable [NormedAddCommGroup E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]

theorem sum_measurable (g : T.F → ℂ) (G : T.Label → ℂ → ℂ → E)
    (hz : ∀ l, G l 0 0 = 0) :
    Measurable (fun ω => ∑' l, G l (T.UfieldInf g ω l) (T.QfieldInf g ω l)) := by
  let S := {l : T.Label | ∃ ω, T.IsActiveLabel ω l}
  have hS : S.Countable := active_countable T
  have : Countable S := hS.to_subtype
  have he (ω : T.V → Bool) :
      (∑' l, G l (T.UfieldInf g ω l) (T.QfieldInf g ω l)) =
      ∑' l : S, G l.val (T.UfieldInf g ω l.val) (T.QfieldInf g ω l.val) := by
    symm
    refine tsum_subtype_eq_of_support_subset (s := S)
      (f := fun l => G l (T.UfieldInf g ω l) (T.QfieldInf g ω l)) ?_
    intro l hl
    by_contra hn
    have h := inactive_fields T ω l (fun hh => hn ⟨ω,hh⟩) g
    exact hl (by simp only [h.1,h.2,hz])
  simp_rw [he]
  exact Measurable.tsum fun l : S => atom_measurable T g l.val (G l.val)

end Weighted

end
end CriticalCharts
