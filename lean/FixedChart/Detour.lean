-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Separation
public import FixedChart.FirstExit
public import FixedChart.SplitPath
public import FixedChart.Tripod

@[expose] public section

/-! # Escape through a short boundary interval
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open SimpleGraph
open _root_.FixedChart.Count
variable {T : PeriodicTriangulation} {p : Patch T} {D : FixedChart.Disk p}
  {P : List T.V} {g : Excursion D P} {η ω : T.V → Bool} {c : Bool} {l : T.Label}
  {a b z : T.V}

/-- A path following a consecutive part of the crosscut, in either
direction, without fixing either endpoint as the first one. -/
def Follows (g : Excursion D P) (q : T.G.Walk a b) : Prop :=
  ∀ u v, traversed q.support u v → traversed g.w.support u v

theorem used_face (q : T.G.Walk a b) (hpart : Follows g q)
    (hz : z ∈ q.support) (hne : z ≠ a) :
    ∃ t j, UsesStep g.w.support (T.triVerts t (j+2)) (T.triVerts t (j+1)) ∧
      traversed q.support (T.triVerts t (j+2)) (T.triVerts t (j+1)) ∧
      ‖T.pos z - T.pos (T.triVerts t j)‖ ≤ T.dMax := by
  obtain ⟨u,hu⟩ := incoming q hz hne
  have hadj := step_adjacency q hu
  rcases hpart u z (Or.inl hu) with h | h
  · obtain ⟨⟨t,j⟩,⟨hz',hu'⟩,_⟩ := T.edge_two_faces hadj.symm
    change T.triVerts t (j+1) = z at hz'
    change T.triVerts t (j+2) = u at hu'
    refine ⟨t,j,by rw [hz',hu']; exact h,by rw [hz',hu']; exact Or.inl hu,?_⟩
    rw [← hz']
    exact T.tri_vertex_dist_le_dMax _ _ _
  · obtain ⟨⟨t,j⟩,⟨hu',hz'⟩,_⟩ := T.edge_two_faces hadj
    change T.triVerts t (j+1) = u at hu'
    change T.triVerts t (j+2) = z at hz'
    refine ⟨t,j,by rw [hz',hu']; exact h,by rw [hz',hu']; exact Or.inr hu,?_⟩
    rw [← hz']
    exact T.tri_vertex_dist_le_dMax _ _ _

/-- A white vertex can occur on the return walk only on the indicated
short part of the original boundary. No simplicity of this walk is needed. -/
structure ShortReturn (R : RightSide g) (η : T.V → Bool) (c : Bool)
    (q w : T.G.Walk a b) (d : ℝ) : Prop where
  region : supported T R.cells w.support
  misses : ∀ u v, traversed q.support u v → ¬ traversed w.support u v
  short : ∀ x ∈ w.support, η x ≠ c → x ∈ D.boundary ∧ ‖T.pos x - T.pos a‖ ≤ d

/-- A long excursion with such a return walk supplies the opposite arm.
We stop on first exit, so all vertices up to the hit lie in the disk. -/
theorem white_arm (hc : VertexCovered T) (par : PlaneParity T)
    (rims : ComponentRimsStatement T) (hr : T.IsRimOfLabel η c l P) (he : Exits p P)
    (R : RightSide g) (hg : Deep g) {q w : T.G.Walk a b} (hp : q.IsPath)
    (hpart : Follows g q) (hq : ∀ v ∈ q.support, η v = c)
    {d s : ℝ} (hw : ShortReturn R η c q w d) (hs : 0 < s)
    (hz : z ∈ q.support) (hfar : s + T.dMax ≤ ‖T.pos z - T.pos a‖) :
    ∃ (v y : T.V) (path : T.G.Walk v y), ‖T.pos v - T.pos a‖ ≤ d ∧ s ≤ ‖T.pos y - T.pos a‖ ∧
      (∀ t ∈ path.support, t ∈ D.inside ∪ D.boundary) ∧
      (∀ t ∈ path.support, η t = !c) := by
  have hne : z ≠ a := by
    rintro rfl
    simp only [sub_self,norm_zero] at hfar
    linarith [T.dMax_pos]
  obtain ⟨t,j,hstep,huse,hd⟩ := used_face q hpart hz hne
  have hesc := facing_escapes rims hr he g (t := t) (j := j) hstep
  obtain ⟨v,q',hvo,hp',hwhite,hin⟩ := first_exit (facing_contained g hg hstep) hesc
  obtain ⟨u,hu,hw'⟩ := escape_hits_return hc par R q w hp hpart hw.region hq
    (t := t) (j := j) hstep huse (hw.misses _ _ huse) hvo q' hwhite
  have hne' : η u ≠ c := by rw [hwhite _ hu]; simp
  obtain ⟨hb,hd'⟩ := hw.short _ hw' hne'
  obtain ⟨path,hbody,hcol⟩ := boundary_to_start q' hvo hp' hwhite hin hu hb
  refine ⟨_,_,path,hd',?_,hbody,hcol⟩
  have htri := dist_triangle (T.pos z) (T.pos (T.triVerts t j)) (T.pos a)
  simp only [dist_eq_norm] at htri
  linarith

theorem supported_reverse {U : Set T.F} {q : T.G.Walk a b}
    (h : supported T U q.support) : supported T U q.reverse.support := by
  intro t j he
  unfold traversed at he
  rw [usesStep_reverse_iff,usesStep_reverse_iff] at he
  exact h t j (Or.symm he)

theorem supported_append {U : Set T.F} {q : T.G.Walk a z} {w : T.G.Walk z b}
    (h : supported T U q.support) (h' : supported T U w.support) :
    supported T U (q.append w).support := by
  intro t j he
  unfold traversed at he
  rw [usesStep_append_iff,usesStep_append_iff] at he
  rcases he with (h1|h2)|(h1|h2)
  · exact h t j (Or.inl h1)
  · exact h' t j (Or.inl h2)
  · exact h t j (Or.inr h1)
  · exact h' t j (Or.inr h2)

theorem exclusive_short {q : T.G.Walk a z} {w : T.G.Walk b z}
    (hmeet : ∀ v ∈ q.support, v ∈ w.support → v = z)
    {u v : T.V} (he : traversed q.support u v) : ¬traversed w.support u v := by
  intro h
  obtain ⟨hu,hv⟩ : u ∈ w.support ∧ v ∈ w.support :=
    h.elim step_mem (fun h => (step_mem h).symm)
  rcases he with h | h
  · exact (step_adjacency q h).ne ((hmeet _ (step_mem h).1 hu).trans (hmeet _ (step_mem h).2 hv).symm)
  · exact (step_adjacency q h).ne ((hmeet _ (step_mem h).1 hv).trans (hmeet _ (step_mem h).2 hu).symm)

end
end FixedChart
