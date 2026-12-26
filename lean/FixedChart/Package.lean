-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Raw

@[expose] public section

/-! # Retaining only the faces carrying weights
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

variable {T : PeriodicTriangulation} {p : Patch T} {B : Frontier p} {A : Diagram B}
    {x y : T.V} (D : DiskCells A) (J : SplitTable B A.edges D.old x y)

include J in
theorem insert_of_table (hx : x ∈ B.D.boundary) (hy : y ∈ B.D.boundary) (c : Bool) :
    ∃ C : Cap p, C.color = c ∧ Nonempty (Insertion D C x y) := by
  let C := J.cap D.contains D.vertices c
  have hu (v : T.V) (h : v ∈ B.D.inside ∪ B.D.boundary) : C.up v = J.embed v := by
    have hv := (J.vertices v).mpr h
    rw [J.same v hv ⟨_,hv⟩ rfl]
    change C.up v = C.vertex.symm (Sum.inl ⟨_,hv⟩)
    exact C.vertex.injective ((C.vertex_up hv).trans (C.vertex.apply_symm_apply _).symm)
  have hc : Copy A C := by
    refine ⟨J.vertices,?_⟩
    intro u hU v hV
    rw [hu u ((J.vertices u).mp hU),hu v ((J.vertices v).mp hV),
      J.same u hU ⟨_,hU⟩ rfl,J.same v hV ⟨_,hV⟩ rfl]
    exact J.edges ⟨_,hU⟩ ⟨_,hV⟩
  refine ⟨C,rfl,⟨⟨hc,J.old,J.strip,J.join,J.index,J.old_id,J.strip_id,J.join_id,?_,?_,?_,?_⟩⟩⟩
  · intro t ht
    exact (J.old_verts t ht).trans (funext fun i => (hu _ (D.vertices t ht i)).symm)
  · intro k
    rw [hu _ (Or.inr (B.at_mem (k+1))),hu _ (Or.inr (B.at_mem k))]
    exact J.strip_verts k
  · rw [hu _ (Or.inr hx)]
    exact J.left
  · rw [hu _ (Or.inr hy)]
    exact J.right

end
end FixedChart
