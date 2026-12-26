-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Caps
public import PercolationRSW.FiniteOrthogonality

@[expose] public section

set_option autoImplicit false

open BulkTransport PercolationRSW
open scoped Classical

namespace FixedChart
noncomputable section

def planeBit (T : PeriodicTriangulation) (l : T.Label) (t : T.F) (j : Fin 3) : Prop :=
  T.vertexOnDualSet l.1 t ∧ T.dualEdgeOfSpoke (t,j) ∉ l.1 ∧ (t,j) ∈ l.2

def sphereBit (S : FiniteSphericalTriangulation) (l : SphereLabel S) (t : S.F)
    (j : Fin 3) : Prop :=
  S.vertexOnDualSet l.1 t ∧ S.dualEdgeOfSpoke (t,j) ∉ l.1 ∧ (t,j) ∈ l.2

private theorem spoke_weight {P Q : Prop} [Decidable P] [Decidable Q]
    (z : ℂ) (h : P ↔ Q) :
    z * (if P then (1 : ℂ) else 0) = if Q then z else 0 := by
  by_cases hp : P
  · rw [ite_eq_left hp, ite_eq_left (h.mp hp), mul_one]
  · rw [ite_eq_right hp, ite_eq_right (mt h.mpr hp), mul_zero]

private theorem plane_Z_bits {T : PeriodicTriangulation} {η : T.V → Bool}
    {l : T.Label} (ha : T.IsActiveLabel η l) (t : T.F) :
    T.Zval η l t = ∑ j : Fin 3, if planeBit T l t j then omega3 ^ j.val else 0 := by
  by_cases ht : T.vertexOnDualSet l.1 t
  · unfold PeriodicTriangulation.Zval
    refine Finset.sum_congr rfl fun j _ => ?_
    apply spoke_weight
    exact ⟨fun h => ⟨ht, h.2⟩, fun h => ⟨ha, h.2⟩⟩
  · rw [BulkTransport.Z_off ht ha]
    simp [planeBit, ht]

private theorem sphere_Z_bits {S : FiniteSphericalTriangulation} {σ : S.V → Bool}
    {l : SphereLabel S} (hl : l ∈ S.labelsOf σ) (t : S.F) :
    S.Zval σ l.1 (l.2 : Set (S.F × Fin 3)) t =
      ∑ j : Fin 3, if sphereBit S l t j then omega3 ^ j.val else 0 := by
  have hdata : (S.IsSimpleDualCircuit l.1 ∧ l.1 ⊆ S.occupiedDualEdges σ) ∧
      ∃ d : S.F × Fin 3, ∀ e : S.F × Fin 3,
        e ∈ l.2 ↔ S.spokeInSameComp l.1 d e := by
    unfold FiniteSphericalTriangulation.labelsOf at hl
    obtain ⟨L, hL, hm⟩ := Finset.mem_biUnion.mp hl
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hm
    refine ⟨(Finset.mem_filter.mp hL).2, d, ?_⟩
    intro e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  obtain ⟨hc, d, hd⟩ := hdata
  by_cases ht : S.vertexOnDualSet l.1 t
  · unfold FiniteSphericalTriangulation.Zval
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases he : S.dualEdgeOfSpoke (t,j) ∈ l.1 <;>
      by_cases hj : (t,j) ∈ l.2 <;> simp [sphereBit,ht,hc.1,hc.2,he,hj]
  · have hoff : S.Zval σ l.1 (l.2 : Set (S.F × Fin 3)) t = 0 := by
      have hn (j : Fin 3) : S.dualEdgeOfSpoke (t,j) ∉ l.1 :=
        fun hj => ht ⟨j, hj⟩
      by_cases h : ∃ i : Fin 3, (t,i) ∈ l.2
      · obtain ⟨i, hi⟩ := h
        have hall (j : Fin 3) : (t,j) ∈ l.2 := by
          have hij : S.spokeInSameComp l.1 (t,i) (t,j) :=
            ⟨hn i, hn j, Or.inr ⟨t, t, ht, ht, Or.inl rfl, Or.inl rfl,
              SimpleGraph.Reachable.refl _⟩⟩
          exact (hd (t,j)).mpr
            (spokeInSameComp_trans S l.1 ((hd (t,i)).mp hi) hij)
        have hsum : (∑ j : Fin 3, omega3 ^ j.val) = 0 := by
          rw [Fin.sum_univ_three]
          simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, omega3_sq]
          exact one_add_omega3_add_sq
        simpa [FiniteSphericalTriangulation.Zval, hn, hall, hc.1, hc.2] using hsum
      · have hnone (j : Fin 3) : (t,j) ∉ l.2 := fun hj => h ⟨j, hj⟩
        simp [FiniteSphericalTriangulation.Zval, hnone]
    rw [hoff]
    simp [sphereBit, ht]

theorem tag_recovery {T : PeriodicTriangulation} {p : Patch T} {ω η : T.V → Bool}
    {l : T.Label} {k : ℕ} (D : Fin k → Cap p) (L : ∀ i, SphereLabel (D i).sphere)
    (hL : ∀ i, L i ∈ (D i).sphere.labelsOf ((D i).spins ω))
    (ha : T.IsActiveLabel η l) (J : Finset (Fin k)) (t : ↥p.w.support)
    (hbit : ∀ j, planeBit T l t.val j ↔
      ∃ i ∈ J, sphereBit (D i).sphere (L i) ((D i).face t).val j)
    (hu : ∀ i ∈ J, ∀ i' ∈ J, ∀ j,
      sphereBit (D i).sphere (L i) ((D i).face t).val j →
      sphereBit (D i').sphere (L i') ((D i').face t).val j → i = i') :
    T.Zval η l t = ∑ i ∈ J, (D i).tag ω (L i) t := by
  have hcap (i : Fin k) : (D i).tag ω (L i) t =
      ∑ j : Fin 3, if sphereBit (D i).sphere (L i) ((D i).face t).val j
        then omega3 ^ j.val else 0 :=
    sphere_Z_bits (S := (D i).sphere) (σ := (D i).spins ω) (l := L i)
      (hL i) ((D i).face t).val
  rw [plane_Z_bits ha t.val]
  simp_rw [hcap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : planeBit T l t.val j
  · obtain ⟨i, hi, hij⟩ := (hbit j).mp hj
    rw [ite_eq_left hj, Finset.sum_eq_single i]
    · rw [ite_eq_left hij]
    · intro i' hi' hne
      exact ite_eq_right (fun h => hne (hu i' hi' i hi j h hij))
    · intro hni
      exact (hni hi).elim
  · rw [ite_eq_right hj]
    symm
    refine Finset.sum_eq_zero fun i hi => ?_
    exact ite_eq_right (fun h => hj ((hbit j).mpr ⟨i, hi, h⟩))

end
end FixedChart
