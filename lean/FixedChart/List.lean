-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.FacePath

@[expose] public section

/-! # The deterministic list of colored caps
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation} {p : Patch T} {B : Frontier p}

abbrev Sides (B : Frontier p) := ∀ P (g : Excursion B.D P), Deep g → Sector B g

/-- The selected cuts and hub colors fix the cap before any sample is
seen. The face may depend on the sample and the particular cut arc. -/
def Provides (W : Sides B) (x y : T.V) (c : Bool) (C : Cap p) : Prop :=
  ∀ (ω η : T.V → Bool), Extends p ω η → ∀ (P : List T.V) (g : Excursion B.D P),
    ∀ hg : Deep g, (∀ v ∈ g.w.support, η v = c) →
    let I := W P g hg
    ∀ i j, i < j → j ≤ I.len → I.atPos i = x → I.atPos j = y →
      Nonempty (FacePath I C ω η c i j)

/-- Incidence and face-selection requirements, with no reference to the
frequency of good collars or the weighted energy. -/
structure Layout (B : Frontier p) where
  regions : Sides B
  faces : ∀ x ∈ B.D.boundary, ∀ y ∈ B.D.boundary, x ≠ y → ∀ c, ∃ C, Provides regions x y c C

def Layouts (T : PeriodicTriangulation) : Prop :=
  ∀ p : Patch T, p.d = T.dMax → ∃ B : Frontier p, Nonempty (Layout B)

theorem finite_menu (L : Layout B) (S : Finset T.V) (hs : ∀ v ∈ S, v ∈ B.cycle) :
    ∃ n : ℕ, n ≤ S.card*S.card*2 ∧ ∃ C : Fin n → Cap p,
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ c, ∃ i, Provides L.regions x y c (C i) := by
  let E := ((S ×ˢ S).filter (fun a => a.1 ≠ a.2)) ×ˢ (Finset.univ : Finset Bool)
  have each (a : ↥E) : ∃ C, Provides L.regions a.val.1.1 a.val.1.2 a.val.2 C := by
    obtain ⟨hxy,hne⟩ := Finset.mem_filter.mp (Finset.mem_product.mp a.property).1
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    exact L.faces _ ((B.on _).mpr (hs _ hx)) _ ((B.on _).mpr (hs _ hy)) hne _
  choose C hC using each
  let e := E.equivFin
  refine ⟨E.card,?_,fun i => C (e.symm i),?_⟩
  · unfold E
    rw [Finset.card_product,Finset.card_univ,Fintype.card_bool]
    exact Nat.mul_le_mul_right 2 ((Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _))
  · intro x hx y hy hne c
    let a : ↥E := ⟨((x,y),c),Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,hne⟩,Finset.mem_univ _⟩⟩
    refine ⟨e a,?_⟩
    dsimp only
    rw [e.symm_apply_apply]
    exact hC a

theorem cycle_length (hc : VertexCovered T) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : Patch T, p.d = T.dMax → 400*T.dMax < p.R →
      ∀ B : Frontier p, (B.cycle.length : ℝ) ≤ C*p.R := by
  obtain ⟨C,hC,h⟩ := shell_count hc
  refine ⟨C,hC,fun p hd hr B => ?_⟩
  have hcount := h p hd hr B.D B.cycle.toFinset
    (fun v hv => (B.on v).mpr (List.mem_toFinset.mp hv))
  rwa [List.toFinset_card_of_nodup B.simple.2.1] at hcount

end
end FixedChart
