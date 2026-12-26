-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Defs
public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Topology.Connected.Clopen

@[expose] public section

/-! # Compact witnesses for the closed hereditary set of crossed quads
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts Topology Set
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Quads

open TopologicalSpace

/-- A separation of a compactum persists on a Vietoris neighbourhood.
The empty compactum is allowed. -/
theorem preconnected_closed {X : Type} [TopologicalSpace X] [T2Space X] [NormalSpace X] :
    IsClosed {K : Compacts X | IsPreconnected (K : Set X)} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro K h
  change ¬ IsPreconnected (K : Set X) at h
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed K.isCompact.isClosed] at h
  push Not at h
  obtain ⟨a,b,ha,hb,hab,hd,hka,hkb⟩ := h
  obtain ⟨U,V,hu,hv,hau,hbv,hd'⟩ := normal_separation ha hb hd
  have hku : ((K : Set X) ∩ U).Nonempty := by
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hkb
    exact ⟨x,hx,hau ((hab hx).resolve_right hx')⟩
  have hkv : ((K : Set X) ∩ V).Nonempty := by
    obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp hka
    exact ⟨x,hx,hbv ((hab hx).resolve_left hx')⟩
  refine ⟨_,?_,(Compacts.isOpen_subsets_of_isOpen (hu.union hv)).inter
    ((Compacts.isOpen_inter_nonempty_of_isOpen hu).inter
      (Compacts.isOpen_inter_nonempty_of_isOpen hv)),hab.trans (union_subset_union hau hbv),hku,hkv⟩
  rintro L ⟨hl,⟨x,hx,hxu⟩,y,hy,hyv⟩ (hc : IsPreconnected (L : Set X))
  rcases hc.subset_or_subset hu hv hd' hl with h|h
  · exact Set.disjoint_left.mp hd' (h hy) hyv
  · exact Set.disjoint_left.mp hd' hxu (h hx)

abbrev Square := unitInterval × unitInterval

def face (u : unitInterval) := range (fun t : unitInterval => (u,t))

def witnesses (S : Set ℂ) : Set (Quad × Compacts Square) :=
  {p | IsPreconnected (p.2 : Set Square) ∧
    ((p.2 : Set Square) ∩ face 0).Nonempty ∧
    ((p.2 : Set Square) ∩ face 1).Nonempty ∧
    p.1.val '' (p.2 : Set Square) ⊆ S}

theorem witnesses_closed {S : Set ℂ} (hS : IsClosed S) : IsClosed (witnesses S) := by
  have side (u : unitInterval) : IsClosed (face u) :=
    (isCompact_range (show Continuous (fun t : unitInterval => (u,t)) by fun_prop)).isClosed
  have hm : Continuous (fun p : Quad × Compacts Square =>
      p.2.map p.1.val p.1.val.continuous) := by
    apply Continuous.compacts_map' (g := fun p : Quad × Compacts Square => fun x => p.1.val x)
      continuous_snd
    unfold Function.uncurry
    fun_prop
  exact (preconnected_closed.preimage continuous_snd).inter
    (((Compacts.isClosed_inter_nonempty_of_isClosed (side 0)).preimage continuous_snd).inter
      (((Compacts.isClosed_inter_nonempty_of_isClosed (side 1)).preimage continuous_snd).inter
        ((Compacts.isClosed_subsets_of_isClosed hS).preimage hm)))

theorem image_witnesses (S : Set ℂ) :
    Prod.fst '' witnesses S = {q | ∃ s ⊆ S, crosses q s} := by
  ext q
  constructor
  · rintro ⟨⟨q,K⟩,⟨hK,h₀,h₁,hS⟩,rfl⟩
    have side (u : unitInterval) (h : ((K : Set Square) ∩ face u).Nonempty) :
        ((q.val '' (K : Set Square)) ∩ range (fun t => q.val (u,t))).Nonempty := by
      obtain ⟨x,hx,t,rfl⟩ := h
      exact ⟨_,⟨_,hx,rfl⟩,t,rfl⟩
    have hc : IsConnected (K : Set Square) := ⟨h₀.mono inter_subset_left,hK⟩
    exact ⟨_,hS,image_subset_range _ _,K.isCompact.image q.val.continuous,
      hc.image _ q.val.continuous.continuousOn,side _ h₀,side _ h₁⟩
  · rintro ⟨s,hs,hr,hc,hk,h₀,h₁⟩
    let K : Compacts Square := ⟨q.val ⁻¹' s, (hc.isClosed.preimage q.val.continuous).isCompact⟩
    have side (u : unitInterval) (h : (s ∩ range (fun t => q.val (u,t))).Nonempty) :
        ((K : Set Square) ∩ face u).Nonempty := by
      obtain ⟨z,hz,t,rfl⟩ := h
      exact ⟨_,hz,t,rfl⟩
    have hK := hk.preimage_of_isClosedMap q.property q.val.continuous.isClosedMap hr
    exact ⟨(q,K),⟨hK.2,side _ h₀,side _ h₁,(image_preimage_subset _ _).trans hs⟩,rfl⟩

/-- Compact projection gives closedness in the uniform embedding topology.
Heredity uses just containment of a subcrossing. -/
theorem crossed_mem {T : PeriodicTriangulation} {X : T.V → ℂ} {ω : T.V → Bool}
    (hS : IsClosed (blackTiles T X ω)) : crossed T X ω ∈ quadSpace := by
  constructor
  · rw [crossed, ← image_witnesses]
    exact isClosedMap_fst_of_compactSpace _ (witnesses_closed hS)
  · rintro q ⟨s,hs,hc⟩ p hp
    obtain ⟨u,hu,hu'⟩ := interior_subset hp s hc
    exact ⟨u,hu.trans hs,hu'⟩

end Quads
end
end FixedChart
