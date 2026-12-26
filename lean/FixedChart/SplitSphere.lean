-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.SplitEuler
public import FixedChart.SplitSimple
public import FixedChart.SplitInj
public import FixedChart.SplitJoin
public import FixedChart.TriangleTable

@[expose] public section

/-! # The elementary vertex split preserves the triangulated sphere
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Splitting.Plan

variable {S : FiniteSphericalTriangulation} (D : Plan S)

def sphere : FiniteSphericalTriangulation where
  V := S.V ⊕ Unit
  G := skeleton D.verts D.face_inj D.all_reverse
  connectedG := skeleton_connected D.face_inj D.all_reverse D.joined D.covered
  F := S.F ⊕ Bool
  verts := D.verts
  verts_injective := D.face_inj
  verts_adj := skeleton_face D.face_inj D.all_reverse
  oppSpoke := other D.all_reverse
  oppSpoke_invol := other_twice D.dart_inj D.all_reverse
  oppSpoke_ne_face := other_distinct D.face_inj D.all_reverse
  oppSpoke_verts_1 := fun t i => congrArg Prod.fst (other_side D.all_reverse (t,i))
  oppSpoke_verts_2 := fun t i => congrArg Prod.snd (other_side D.all_reverse (t,i))
  spoke_injective := spoke_simple D.verts D.dart_inj D.face_inj _ (other_side D.all_reverse)
    D.joined (by rw [Fintype.card_sum,Fintype.card_bool]; have := Fintype.card_pos (α := S.F); omega)
  edge_covered := by
    rintro _ _ ⟨⟨t,j⟩,he⟩
    exact ⟨t,j,Prod.mk.inj he⟩
  oriented_edge_unique := by
    intro t u i j ha hb
    exact Prod.mk.inj (D.dart_inj (a₁ := (t,i)) (a₂ := (u,j)) (Prod.ext ha hb))
  dual_connected := table_connected D.face_inj D.dart_inj D.all_reverse D.joined
  euler_sphere := plan_euler D _ D.dart_inj (fun _ _ => Iff.rfl)

theorem ordinary {u w : S.V} (hu : u ≠ D.a) (hw : w ≠ D.a) :
    D.sphere.G.Adj (Sum.inl u) (Sum.inl w) ↔ S.G.Adj u w := by
  change (∃ d, side D.verts d = (Sum.inl u,Sum.inl w)) ↔ _
  constructor
  · rintro ⟨⟨t|b,i⟩,he⟩
    · have hc := congrArg (Prod.map D.collapse D.collapse) he
      change (D.collapse (D.verts (.inl t) (i+1)),D.collapse (D.verts (.inl t) (i+2))) =
        (u,w) at hc
      rw [collapse_old,collapse_old] at hc
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hc
      exact S.verts_adj _ _ _ (PeriodicTriangulation.fin3_add2_ne_add1 i).symm
    · cases b <;> fin_cases i <;> simp [side,verts,hub] at he <;> grind
  · intro h
    obtain ⟨t,i,hi,hj⟩ := S.edge_covered h
    exact ⟨(.inl t,i),by simp [side,verts,lift,hi,hj,hu,hw]⟩

end Splitting.Plan
end
end FixedChart
