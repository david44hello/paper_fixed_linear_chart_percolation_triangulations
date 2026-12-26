-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Block

@[expose] public section

/-! # Ears and maximal biconnected blocks

Version 1.
-/

set_option autoImplicit false

open SimpleGraph

namespace FixedChart
noncomputable section
namespace Block

variable {V : Type} {G : SimpleGraph V} {K A : Set V}

/-- Adjoining a simple path between two distinct vertices of a strong
set preserves connectivity after deletion of any one vertex. -/
theorem strong_ear (h : Strong G K) {a b : V}
    (ha : a ∈ K) (hb : b ∈ K) (hne : a ≠ b)
    (q : G.Walk a b) (hp : q.IsPath) :
    Strong G (K ∪ {v | v ∈ q.support}) := by
  classical
  clear hne
  intro z x y hx hy hxz hyz
  let L : Set V := K ∪ {v | v ∈ q.support}
  -- At least one arm from the split vertex to K avoids z.
  have reach (t : V) (ht : t ∈ L) (htz : t ≠ z) :
      ∃ u ∈ K, ∃ p : G.Walk u t,
        ∀ v ∈ p.support, v ∈ L ∧ v ≠ z := by
    change t ∈ K ∨ t ∈ q.support at ht
    rcases ht with ht | ht
    · refine ⟨t, ht, Walk.nil, ?_⟩
      intro v hv
      rw [Walk.support_nil, List.mem_singleton] at hv
      subst v
      exact ⟨Or.inl ht, htz⟩
    · obtain ⟨_, _, hl, hr, hmeet⟩ := split_path hp ht
      by_cases hz : z ∈ (q.takeUntil t ht).support
      · have hz' : z ∉ (q.dropUntil t ht).reverse.support := by
          intro hz'
          exact htz (hmeet z hz hz').symm
        refine ⟨b, hb, (q.dropUntil t ht).reverse, ?_⟩
        intro v hv
        exact ⟨Or.inr (hr hv), fun e => hz' (e ▸ hv)⟩
      · refine ⟨a, ha, q.takeUntil t ht, ?_⟩
        intro v hv
        exact ⟨Or.inr (hl hv), fun e => hz (e ▸ hv)⟩
  obtain ⟨u, hu, p, hpu⟩ := reach x hx hxz
  obtain ⟨v, hv, r, hrv⟩ := reach y hy hyz
  obtain ⟨w, hw⟩ := h z u v hu hv
    (hpu u p.start_mem_support).2 (hrv v r.start_mem_support).2
  refine ⟨(p.reverse.append w).append r, ?_⟩
  intro t ht
  rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff,
    Walk.support_reverse, List.mem_reverse] at ht
  rcases ht with (ht | ht) | ht
  · exact hpu t ht
  · exact ⟨Or.inl (hw t ht).1, (hw t ht).2⟩
  · exact hrv t ht

/-- Every simple path in the ambient set between distinct vertices of
a maximal block lies entirely in that block. -/
theorem MaxBlock.ear (h : MaxBlock G A K) {a b : V}
    (ha : a ∈ K) (hb : b ∈ K) (hne : a ≠ b)
    (q : G.Walk a b) (hp : q.IsPath)
    (hcol : ∀ v ∈ q.support, v ∈ A) :
    ∀ v ∈ q.support, v ∈ K := by
  have hA : K ∪ {v | v ∈ q.support} ⊆ A := by
    intro v hv
    rcases hv with hv | hv
    · exact h.1 hv
    · exact hcol v hv
  have hK : K ∪ {v | v ∈ q.support} ⊆ K :=
    h.2.2 _ Set.subset_union_left hA (strong_ear h.2.1 ha hb hne q hp)
  intro v hv
  exact hK (Or.inr hv)

/-- A strong subset of a finite graph extends to a maximal strong
subset of any prescribed ambient set containing it. -/
theorem exists_block [Finite V] {U : Set V}
    (hU : Strong G U) (h : U ⊆ A) :
    ∃ K, U ⊆ K ∧ MaxBlock G A K := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  let S : Finset (Set V) :=
    Finset.univ.filter (fun L : Set V => U ⊆ L ∧ L ⊆ A ∧ Strong G L)
  have hmem (L : Set V) :
      L ∈ S ↔ U ⊆ L ∧ L ⊆ A ∧ Strong G L := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hne : S.Nonempty :=
    ⟨U, (hmem U).mpr ⟨fun _ hx => hx, h, hU⟩⟩
  obtain ⟨K, hK, hmax⟩ :=
    Finset.exists_max_image S (fun L => L.ncard) hne
  obtain ⟨hUK, hKA, hstrong⟩ := (hmem K).mp hK
  refine ⟨K, hUK, hKA, hstrong, ?_⟩
  intro L hKL hLA hL
  have hcard : L.ncard ≤ K.ncard :=
    hmax L ((hmem L).mpr ⟨fun _ hx => hKL (hUK hx), hLA, hL⟩)
  by_contra hLK
  have hlt : K ⊂ L := ⟨hKL, hLK⟩
  exact (not_lt_of_ge hcard) (Set.ncard_lt_ncard hlt (Set.toFinite L))

end Block
end
end FixedChart
