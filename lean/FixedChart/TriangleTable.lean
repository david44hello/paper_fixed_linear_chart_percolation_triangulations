-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Splitting

@[expose] public section

/-! # Connectivity of the primal and dual graphs of paired triangles
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Splitting
open SimpleGraph

variable {V F : Type} {v : F → Fin 3 → V}

def skeleton (v : F → Fin 3 → V) (hf : ∀ t, Function.Injective (v t))
    (hc : Complete v) : SimpleGraph V where
  Adj u w := ∃ d, side v d = (u,w)
  symm := ⟨by
    rintro u w ⟨d,hd⟩
    obtain ⟨e,he⟩ := hc d
    exact ⟨e,by rw [he,hd]; rfl⟩⟩
  loopless := ⟨by
    rintro u ⟨⟨t,i⟩,h⟩
    obtain ⟨ha,hb⟩ := Prod.mk.inj h
    exact PeriodicTriangulation.fin3_add2_ne_add1 i (hf t (hb.trans ha.symm))⟩

theorem skeleton_face (hf : ∀ t, Function.Injective (v t)) (hc : Complete v)
    (t : F) (i j : Fin 3) (h : i ≠ j) :
    (skeleton v hf hc).Adj (v t i) (v t j) := by
  have aux : ∀ i j : Fin 3, i ≠ j →
      ∃ k : Fin 3, (k+1 = i ∧ k+2 = j) ∨ (k+2 = i ∧ k+1 = j) := by decide
  obtain ⟨k,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := aux i j h
  · exact ⟨(t,k),rfl⟩
  · exact SimpleGraph.Adj.symm (G := skeleton v hf hc) ⟨(t,k),rfl⟩

theorem skeleton_connected [Nonempty V] (hf : ∀ t, Function.Injective (v t))
    (hc : Complete v) (hj : Joined v) (hv : ∀ u, ∃ t i, v t i = u) :
    (skeleton v hf hc).Connected := by
  let G := skeleton v hf hc
  have within (t : F) (i j : Fin 3) : G.Reachable (v t i) (v t j) := by
    by_cases he : i = j
    · rw [he]
    · exact (skeleton_face hf hc t i j he).reachable
  refine ⟨fun x y => ?_⟩
  obtain ⟨s,i,rfl⟩ := hv x
  obtain ⟨t,j,rfl⟩ := hv y
  have h := hj s t
  induction h generalizing j with
  | refl => exact within s i j
  | @tail u w _ huw ih =>
    obtain ⟨m,n,he⟩ := huw
    have eq : v u (m+1) = v w (n+2) := congrArg Prod.fst he
    have h₀ := ih (m+1)
    rw [eq] at h₀
    exact h₀.trans (within _ _ j)

def other (hc : Complete v) (d : F × Fin 3) := Classical.choose (hc d)

theorem other_side (hc : Complete v) (d : F × Fin 3) :
    side v (other hc d) = (side v d).swap := Classical.choose_spec (hc d)

theorem other_twice (hi : Function.Injective (side v)) (hc : Complete v)
    (d : F × Fin 3) : other hc (other hc d) = d :=
  hi (by rw [other_side,other_side,Prod.swap_swap])

theorem other_distinct (hf : ∀ t, Function.Injective (v t)) (hc : Complete v)
    (d : F × Fin 3) : (other hc d).1 ≠ d.1 := by
  intro he
  have hh := other_side hc d
  simp only [side,Prod.swap_prod_mk,he,Prod.mk.injEq] at hh
  exact PeriodicTriangulation.fin3_opp_impossible _ _ (hf _ hh.1) (hf _ hh.2)

theorem table_connected [Nonempty F] (hf : ∀ t, Function.Injective (v t))
    (hi : Function.Injective (side v)) (hc : Complete v) (hj : Joined v) :
    (SimpleGraph.fromRel (fun t u : F => ∃ j : Fin 3, (other hc (t,j)).1 = u)).Connected := by
  refine ⟨fun s t => (SimpleGraph.reachable_iff_reflTransGen _ _).mpr ?_⟩
  refine Relation.ReflTransGen.mono ?_ s t (hj s t)
  rintro a b ⟨i,j,h⟩
  have he : other hc (a,i) = (b,j) := hi (by rw [other_side,h,Prod.swap_swap])
  rw [SimpleGraph.fromRel_adj]
  exact ⟨fun hab => other_distinct hf hc (a,i) ((congrArg Prod.fst he).trans hab.symm),
    Or.inl ⟨i,congrArg Prod.fst he⟩⟩

namespace Plan
variable {S : FiniteSphericalTriangulation} (D : Plan S)

theorem covered (z : S.V ⊕ Unit) : ∃ t i, D.verts t i = z := by
  rcases z with u|⟨⟩
  · by_cases h : u = D.a
    · subst u
      exact ⟨.inr true,0,rfl⟩
    obtain ⟨w⟩ := S.connectedG u D.a
    have ha : ∃ y, S.G.Adj u y := by
      generalize heq : D.a = a at w h
      cases w with
      | nil => exact (h rfl).elim
      | cons he _ => exact ⟨_,he⟩
    obtain ⟨y,hy⟩ := ha
    obtain ⟨t,j,hj,_⟩ := S.edge_covered hy
    refine ⟨.inl t,j+1,?_⟩
    simp [verts,lift,hj,h]
  · exact ⟨.inr true,1,rfl⟩

end Plan
end Splitting
end
end FixedChart
