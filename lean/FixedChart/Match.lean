-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Rectangle

@[expose] public section

/-! # Matching the six cut endpoints
Version 1. -/

set_option autoImplicit false

open PercolationRSW SimpleGraph

namespace FixedChart
noncomputable section
namespace Collar

/-- Three disjoint monochromatic strips determine six distinct port
colors and an ordered crossing word. -/
theorem match_cuts {T : PeriodicTriangulation} {n : ℂ} {r s : ℝ}
    (E : Set (T.V → Bool))
    (hw : ∀ ω ∈ E, ∃ (w : Fin 3 → Strip T n r s) (c : Fin 3 → Bool),
      separate w ∧ ∀ i, ∀ v ∈ (w i).path.support, ω v = c i) :
    MatchedBy E (cutEvent T n r s) := by
  classical
  intro ω hω
  obtain ⟨w, c, hsep, hc⟩ := hw ω hω
  let f : Fin 3 × Bool → Port T := fun p => (w p.1).port p.2
  have hmem (p : Fin 3 × Bool) :
      (f p).2.1 ∈ (w p.1).path.support := by
    rcases p with ⟨i, b⟩
    cases b
    · exact Walk.start_mem_support (w i).path
    · exact Walk.end_mem_support (w i).path
  have htag (p : Fin 3 × Bool) : (f p).1 = p.2 := by
    rcases p with ⟨i, b⟩
    cases b <;> rfl
  have hf : Function.Injective f := by
    intro p q hpq
    apply Prod.ext
    · by_contra hne
      have hp := hmem p
      rw [hpq] at hp
      exact Set.disjoint_left.mp (hsep hne) hp (hmem q)
    · rw [← htag p, ← htag q, hpq]
  let S : Finset (Port T) := Finset.univ.image f
  let color : S → Bool := fun v => c (Function.invFun f v.val).1
  refine ⟨S, color, ?_, ?_⟩
  · unfold S
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ]
    norm_num [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  · intro η hη
    have hport (p : Fin 3 × Bool) : η (f p) = c p.1 := by
      have hp : f p ∈ S :=
        Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
      calc
        η (f p) = c (Function.invFun f (f p)).1 := hη ⟨f p, hp⟩
        _ = c p.1 := by rw [Function.leftInverse_invFun hf p]
    let x : Fin 3 → ℝ := fun i => abscissa n (w i).contact
    let σ : Equiv.Perm (Fin 3) := Tuple.sort x
    have hsep' : separate (w ∘ σ) := by
      intro i j hij
      exact hsep (show σ i ≠ σ j from fun h => hij (σ.injective h))
    have hord : ordered (w ∘ σ) := Tuple.monotone_sort x
    refine ⟨c ∘ σ, w ∘ σ, hsep', hord, ?_, ?_⟩
    · intro i
      exact hc (σ i)
    · intro i b
      exact hport (σ i, b)

end Collar
end
end FixedChart
