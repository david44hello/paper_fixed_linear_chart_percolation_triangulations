-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Defs
public import FixedChart.Splitting

@[expose] public section

/-! # Injectivity of the triangle table after a vertex split
Version 1. -/

set_option autoImplicit false

open PercolationRSW

namespace FixedChart
noncomputable section

namespace Splitting.Plan

variable {S : FiniteSphericalTriangulation} (D : Plan S)

private theorem hubs_ne : D.hub true ≠ D.hub false := by
  simp [hub]

private theorem three_injective {α : Type} (v : Fin 3 → α)
    (h01 : v 0 ≠ v 1) (h02 : v 0 ≠ v 2) (h12 : v 1 ≠ v 2) :
    Function.Injective v := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact (h01 h).elim
  · exact (h02 h).elim
  · exact (h01 h.symm).elim
  · rfl
  · exact (h12 h).elim
  · exact (h02 h.symm).elim
  · exact (h12 h.symm).elim
  · rfl

/-- Each lifted or joining triangle has three distinct vertices. -/
theorem face_inj : ∀ t, Function.Injective (D.verts t) := by
  intro t
  cases t with
  | inl t =>
    intro i j h
    apply S.verts_injective t
    simpa only [collapse_old] using congrArg D.collapse h
  | inr b =>
    cases b
    · apply three_injective
      · exact fun h => D.ay.ne (congrArg D.collapse h)
      · exact D.hubs_ne
      · exact fun h => D.ay.ne (congrArg D.collapse h.symm)
    · apply three_injective
      · exact D.hubs_ne
      · exact fun h => D.ax.ne (congrArg D.collapse h)
      · exact fun h => D.ax.ne (congrArg D.collapse h)

private theorem collapse_dart (d : S.F × Fin 3) :
    Prod.map D.collapse D.collapse (side D.verts (.inl d.1, d.2)) =
      side S.verts d :=
  Prod.ext (D.collapse_old d.1 (d.2 + 1)) (D.collapse_old d.1 (d.2 + 2))

private theorem flags_at_x (d : S.F × Fin 3)
    (h : side S.verts d = (D.a, D.x)) :
    D.flag d.1 = true ∧ D.flag (S.oppSpoke d).1 = false := by
  have ha : (side S.verts d).1 = D.a := congrArg Prod.fst h
  have hx : (side S.verts d).2 = D.x := congrArg Prod.snd h
  rcases D.turns d ha with ⟨_, hf⟩ | ⟨hy, _⟩ | ⟨hn, _⟩
  · exact hf
  · exact (D.xy (hx.symm.trans hy)).elim
  · exact (hn hx).elim

private theorem flags_at_y (d : S.F × Fin 3)
    (h : side S.verts d = (D.a, D.y)) :
    D.flag d.1 = false ∧ D.flag (S.oppSpoke d).1 = true := by
  have ha : (side S.verts d).1 = D.a := congrArg Prod.fst h
  have hy : (side S.verts d).2 = D.y := congrArg Prod.snd h
  rcases D.turns d ha with ⟨hx, _⟩ | ⟨_, hf⟩ | ⟨_, hn, _⟩
  · exact (D.xy (hx.symm.trans hy)).elim
  · exact hf
  · exact (hn hy).elim

/-- A lifted side cannot coincide with a directed side of either
joining triangle. For an incoming side, read the turn on its opposite. -/
private theorem old_ne_join (d : S.F × Fin 3) (b : Bool) (j : Fin 3) :
    side D.verts (.inl d.1, d.2) ≠ side D.verts (.inr b, j) := by
  intro h
  have hc := (D.collapse_dart d).symm.trans
    (congrArg (Prod.map D.collapse D.collapse) h)
  have ho := (opp (S := S) d).trans (congrArg Prod.swap hc)
  have hn : side S.verts d ≠ (D.a, D.a) := by
    intro he
    have hadj := S.verts_adj d.1 (d.2 + 1) (d.2 + 2)
      (PeriodicTriangulation.fin3_add2_ne_add1 d.2).symm
    exact hadj.ne ((congrArg Prod.fst he).trans (congrArg Prod.snd he).symm)
  have hHW : D.lift true D.a ≠ D.hub false := by simp [lift, hub]
  have hWH : D.lift false D.a ≠ D.hub true := by simp [lift, hub]
  rw [D.old_side d] at h
  cases b <;> fin_cases j
  · -- y → W
    change side S.verts d = (D.y, D.a) at hc
    have hf := (D.flags_at_y (S.oppSpoke d) ho).2
    rw [S.oppSpoke_invol] at hf
    rw [hc, hf] at h
    exact hHW (congrArg Prod.snd h)
  · -- W → H
    exact hn hc
  · -- H → y
    change side S.verts d = (D.a, D.y) at hc
    have hf := (D.flags_at_y d hc).1
    rw [hc, hf] at h
    exact hWH (congrArg Prod.fst h)
  · -- W → x
    change side S.verts d = (D.a, D.x) at hc
    have hf := (D.flags_at_x d hc).1
    rw [hc, hf] at h
    exact hHW (congrArg Prod.fst h)
  · -- x → H
    change side S.verts d = (D.x, D.a) at hc
    have hf := (D.flags_at_x (S.oppSpoke d) ho).2
    rw [S.oppSpoke_invol] at hf
    rw [hc, hf] at h
    exact hWH (congrArg Prod.snd h)
  · -- H → W
    exact hn hc

/-- The two joining triangles share no directed side. Their common
hub edge occurs with opposite orientations. -/
private theorem join_ne (i j : Fin 3) :
    side D.verts (.inr true, i) ≠ side D.verts (.inr false, j) := by
  intro h
  have h₁ := congrArg D.collapse (congrArg Prod.fst h)
  have h₂ := congrArg D.collapse (congrArg Prod.snd h)
  fin_cases i <;> fin_cases j
  · exact D.ay.ne h₁
  · exact D.ax.ne h₂.symm
  · exact D.xy h₂
  · exact D.xy h₁
  · exact D.ax.ne h₁.symm
  · exact D.ax.ne h₁.symm
  · exact D.ay.ne h₁
  · exact D.hubs_ne (congrArg Prod.fst h)
  · exact D.ay.ne h₂

/-- Every directed edge of the split table occurs on a unique dart. -/
theorem dart_inj : Function.Injective (side D.verts) := by
  rintro ⟨s, i⟩ ⟨t, j⟩ h
  rcases s with u | b <;> rcases t with v | c
  · have hs : side S.verts (u, i) = side S.verts (v, j) :=
      (D.collapse_dart (u, i)).symm.trans
        ((congrArg (Prod.map D.collapse D.collapse) h).trans
          (D.collapse_dart (v, j)))
    simp only [side, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := S.oriented_edge_unique hs.1 hs.2
    rfl
  · exact (D.old_ne_join (u, i) c j h).elim
  · exact (D.old_ne_join (v, j) b i h.symm).elim
  · have hbc : b = c := by
      cases b <;> cases c
      · rfl
      · exact (D.join_ne j i h.symm).elim
      · exact (D.join_ne i j h).elim
      · rfl
    subst c
    have hij : i + 1 = j + 1 :=
      D.face_inj (.inr b) (congrArg Prod.fst h)
    have cancel : ∀ k l : Fin 3, k + 1 = l + 1 → k = l := by decide
    exact Prod.ext rfl (cancel i j hij)

end Splitting.Plan
end
end FixedChart
