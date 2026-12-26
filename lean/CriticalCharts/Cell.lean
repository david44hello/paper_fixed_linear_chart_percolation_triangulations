module
public import CriticalCharts.Defs

@[expose] public section

/-! # Period cells and the effective label index
Version 1. The Cramer coordinates give a measurable half-open cell.
A finite circuit and one spoke determine each active component. -/

open MeasureTheory PercolationRSW Set

namespace CriticalCharts
noncomputable section

variable (T : PeriodicTriangulation)

def coord₁ (z : ℂ) : ℝ :=
  (z.re * T.v₂.im - z.im * T.v₂.re) / (T.v₁.re * T.v₂.im - T.v₁.im * T.v₂.re)

def coord₂ (z : ℂ) : ℝ :=
  (T.v₁.re * z.im - T.v₁.im * z.re) / (T.v₁.re * T.v₂.im - T.v₁.im * T.v₂.re)

private theorem resolve (z : ℂ) :
    z = (coord₁ T z : ℂ) * T.v₁ + (coord₂ T z : ℂ) * T.v₂ := by
  have hd := T.lattice_indep
  apply Complex.ext <;>
    simp only [coord₁, coord₂, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd] <;> ring

theorem coord_eval (s t : ℝ) :
    coord₁ T ((s : ℂ)*T.v₁ + (t : ℂ)*T.v₂) = s ∧
    coord₂ T ((s : ℂ)*T.v₁ + (t : ℂ)*T.v₂) = t := by
  have hd := T.lattice_indep
  simp only [coord₁, coord₂, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul]
  constructor <;> rw [div_eq_iff hd] <;> ring

theorem cell_iff (z : ℂ) :
    z ∈ cell T ↔ coord₁ T z ∈ Ico (0 : ℝ) 1 ∧ coord₂ T z ∈ Ico (0 : ℝ) 1 := by
  constructor
  · rintro ⟨s,hs,t,ht,rfl⟩
    rw [(coord_eval T s t).1, (coord_eval T s t).2]
    exact ⟨hs,ht⟩
  · exact fun h => ⟨_,h.1,_,h.2,resolve T z⟩

theorem cell_measurable : MeasurableSet (cell T) := by
  have h : cell T = (coord₁ T ⁻¹' Ico (0 : ℝ) 1) ∩ (coord₂ T ⁻¹' Ico (0 : ℝ) 1) :=
    Set.ext (cell_iff T)
  rw [h]
  have h₁ : Continuous (coord₁ T) := by unfold coord₁; fun_prop
  have h₂ : Continuous (coord₂ T) := by unfold coord₂; fun_prop
  exact (measurableSet_Ico.preimage h₁.measurable).inter (measurableSet_Ico.preimage h₂.measurable)

private theorem translate_iff (z : ℂ) (a b : ℤ) :
    z - (a : ℂ) * T.v₁ - (b : ℂ) * T.v₂ ∈ cell T ↔
      ⌊coord₁ T z⌋ = a ∧ ⌊coord₂ T z⌋ = b := by
  have he : z - (a : ℂ) * T.v₁ - (b : ℂ) * T.v₂ =
      ((coord₁ T z - a : ℝ) : ℂ) * T.v₁ + ((coord₂ T z - b : ℝ) : ℂ) * T.v₂ := by
    push_cast
    linear_combination resolve T z
  rw [cell_iff, he, (coord_eval T _ _).1, (coord_eval T _ _).2, Int.floor_eq_iff, Int.floor_eq_iff]
  simp only [mem_Ico, sub_nonneg, sub_lt_iff_lt_add, add_comm (1 : ℝ)]

theorem cell_tiles (z : ℂ) :
    ∃! a : ℤ × ℤ, z - (a.1 : ℂ) * T.v₁ - (a.2 : ℂ) * T.v₂ ∈ cell T := by
  refine ⟨(⌊coord₁ T z⌋,⌊coord₂ T z⌋), (translate_iff T z _ _).mpr ⟨rfl,rfl⟩, ?_⟩
  intro a ha
  obtain ⟨h₁,h₂⟩ := (translate_iff T z _ _).mp ha
  exact Prod.ext h₁.symm h₂.symm

/-- The union of active labels over *all* configurations is countable,
even though the type of arbitrary sets of spokes need not be. -/
theorem active_countable : {l : T.Label | ∃ ω, T.IsActiveLabel ω l}.Countable := by
  let label : (Finset (Sym2 T.F) × (T.F × Fin 3)) → T.Label :=
    fun x => (x.1, {d | T.spokeInSameComp x.1 x.2 d})
  apply (Set.countable_range label).mono
  rintro ⟨L,C⟩ ⟨ω,_,_,d,_,hd⟩
  exact ⟨(L,d),Prod.ext rfl hd.symm⟩

end
end CriticalCharts
