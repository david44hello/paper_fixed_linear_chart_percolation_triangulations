-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Defs
public import FixedChart.Splitting

@[expose] public section

/-! # A connected table with more than two faces has simple dual
Version 1. -/

namespace FixedChart
noncomputable section

namespace Splitting

private theorem only_neighbor_of_two_sides {V F : Type} {v : F → Fin 3 → V}
    (hinj : Function.Injective (side v)) {t u : F} (i b : Fin 3)
    (h₀ : side v (u, b + 1) = (side v (t, i)).swap)
    (h₁ : side v (u, b) = (side v (t, i + 1)).swap)
    {w : F} (hw : Near v t w) : w = u := by
  have ha : v u (b + 1 + 2) = v t (i + 1) := congrArg Prod.snd h₀
  have hb : v u (b + 1) = v t (i + 1 + 2) := congrArg Prod.fst h₁
  have e₁ : ∀ x : Fin 3, x + 2 + 1 = x + 1 + 2 := by decide
  have e₂ : ∀ x : Fin 3, x + 2 + 2 = x + 1 := by decide
  have h₂ : side v (u, b + 2) = (side v (t, i + 2)).swap := by
    apply Prod.ext
    · change v u (b + 2 + 1) = v t (i + 2 + 2)
      rw [e₁ b, e₂ i]
      exact ha
    · change v u (b + 2 + 2) = v t (i + 2 + 1)
      rw [e₂ b, e₁ i]
      exact hb
  obtain ⟨k, j, he⟩ := hw
  have hmatch : ∃ l : Fin 3, side v (u, l) = (side v (t, k)).swap := by
    have cases₃ : ∀ x y : Fin 3, y = x ∨ y = x + 1 ∨ y = x + 2 := by decide
    rcases cases₃ i k with h | h | h
    · rw [h]
      exact ⟨b + 1, h₀⟩
    · rw [h]
      exact ⟨b, h₁⟩
    · rw [h]
      exact ⟨b + 2, h₂⟩
  obtain ⟨l, hl⟩ := hmatch
  have he' : (side v (t, k)).swap = side v (w, j) :=
    congrArg Prod.swap he
  exact congrArg Prod.fst (hinj (he'.symm.trans hl.symm))

theorem spoke_simple {V F : Type} [Fintype F] (v : F → Fin 3 → V)
    (hinj : Function.Injective (side v)) (hf : ∀ t, Function.Injective (v t))
    (ho : F × Fin 3 → F × Fin 3) (hop : ∀ d, side v (ho d) = (side v d).swap)
    (hj : Joined v) (hcard : 2 < Fintype.card F) (t : F) :
    Function.Injective (fun j : Fin 3 => (ho (t,j)).1) := by
  intro j k heq
  change (ho (t, j)).1 = (ho (t, k)).1 at heq
  by_contra hne
  have order : ∀ x y : Fin 3, x ≠ y → y = x + 1 ∨ x = y + 1 := by decide
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, (ho (t, i)).1 = (ho (t, i + 1)).1 := by
    rcases order j k hne with h | h
    · subst k
      exact ⟨j, heq⟩
    · subst j
      exact ⟨k, heq.symm⟩
  obtain ⟨u, a, b, h₀, h₁⟩ : ∃ (u : F) (a b : Fin 3),
      side v (u, a) = (side v (t, i)).swap ∧
      side v (u, b) = (side v (t, i + 1)).swap := by
    refine ⟨(ho (t, i)).1, (ho (t, i)).2, (ho (t, i + 1)).2,
      hop (t, i), ?_⟩
    rw [hi]
    exact hop (t, i + 1)
  have ha : v u (a + 1) = v t (i + 2) := congrArg Prod.fst h₀
  have hb : v u (b + 2) = v t (i + 1 + 1) := congrArg Prod.snd h₁
  have step : ∀ x : Fin 3, x + 1 + 1 = x + 2 := by decide
  rw [step i] at hb
  have align : ∀ x y : Fin 3, x + 1 = y + 2 → x = y + 1 := by decide
  have hab : a = b + 1 := align a b (hf u (ha.trans hb.symm))
  subst a
  have hr₀ : side v (t, i + 1) = (side v (u, b)).swap :=
    congrArg Prod.swap h₁.symm
  have hr₁ : side v (t, i) = (side v (u, b + 1)).swap :=
    congrArg Prod.swap h₀.symm
  have hfaces : ∀ w : F, w = t ∨ w = u := by
    intro w
    have path := hj t w
    induction path with
    | refl => exact Or.inl rfl
    | tail _ hnear ih =>
      rcases ih with h | h
      · rw [h] at hnear
        exact Or.inr (only_neighbor_of_two_sides hinj i b h₀ h₁ hnear)
      · rw [h] at hnear
        exact Or.inl (only_neighbor_of_two_sides hinj b i hr₀ hr₁ hnear)
  let f : Bool → F := fun c => if c then t else u
  have hsurj : Function.Surjective f := by
    intro w
    rcases hfaces w with h | h
    · exact ⟨true, h.symm⟩
    · exact ⟨false, h.symm⟩
  have hle := Fintype.card_le_of_surjective f hsurj
  rw [Fintype.card_bool] at hle
  exact (not_le_of_gt hcard) hle

end Splitting
end
end FixedChart
