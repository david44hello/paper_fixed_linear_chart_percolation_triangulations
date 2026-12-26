-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Cone

@[expose] public section

/-! # Cutting a triangulated polygon along a simple interior path
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open Chain SimpleGraph
open _root_.FixedChart.Count
open scoped Sym2

variable {T : PeriodicTriangulation} {p : Patch T}

def corner (T : PeriodicTriangulation) (S : Finset T.F) (u : T.V) :=
  ∃ t ∈ S, ∃ j, T.triVerts t j = u

def facetEdge (T : PeriodicTriangulation) (S : Finset T.F) (u v : T.V) :=
  ∃ t ∈ S, ∃ j : Fin 3, s(T.triVerts t (j+2), T.triVerts t (j+1)) = s(u,v)

def Proper (M : Polygon p) {a b : T.V} (q : T.G.Walk a b) : Prop :=
  q.IsPath ∧ a ≠ b ∧ a ∈ M.B.D.boundary ∧ b ∈ M.B.D.boundary ∧
    (∀ v ∈ q.support, v ≠ a → v ≠ b → v ∈ M.B.D.inside) ∧
    (∀ u v, UsesStep q.support u v → s(u,v) ∈ M.edges) ∧
    ∃ v ∈ q.support, v ∈ M.B.D.inside

/-- The two polygons bounded by a simple crosscut and the two old
boundary arcs. Their common vertices are on the cut. The boundary of
the right polygon traverses the old arc in reverse. -/
structure Division (M : Polygon p) {a b : T.V} (q : T.G.Walk a b) where
  start : ℕ
  len : ℕ
  short : len < M.B.cycle.length
  first : M.B.atIndex start = a
  last : M.B.atIndex (start+len) = b
  R : Finset T.F
  L : Finset T.F
  partition : M.old = R ∪ L
  overlap : ∀ z, corner T R z → corner T L z → z ∈ q.support
  side : ∀ t j, UsesStep q.support (T.triVerts t (j+2)) (T.triVerts t (j+1)) →
    t ∈ R ∧ (T.oppSpoke (t,j)).1 ∉ R
  arc : ∀ i < len, facetEdge T R (M.B.atIndex (start+i)) (M.B.atIndex (start+i+1))
  outside : (T.dualGraph.induce (R : Set T.F)ᶜ).Preconnected
  contour : ∀ f : T.V → T.V → ℤ, (∑ t ∈ R, triangle f (T.triVerts t)) =
      walk f q.support - across f (fun i => M.B.atIndex (start+i)) len

/-- Polygonal Jordan separation for a triangulated disk, with the
oriented boundary of the right half as a chain of edges. -/
def CrosscutTheorem (T : PeriodicTriangulation) : Prop :=
  ∀ {p : Patch T} (M : Polygon p) {a b : T.V} (q : T.G.Walk a b),
    Proper M q → Nonempty (Division M q)

theorem facet_side {S : Finset T.F} {u v : T.V} (h : facetEdge T S u v) :
    sideEdge T (S : Set T.F) u v := by
  obtain ⟨t,ht,j,hj⟩ := h
  intro f k hf
  have he : s(T.triVerts f (k+2),T.triVerts f (k+1)) = s(u,v) := Sym2.eq_iff.mpr hf
  rcases Sym2.eq_iff.mp (hj.trans he.symm) with e | e
  · obtain ⟨_,_,huniq⟩ := T.edge_two_faces
      (T.tri_adj f (k+2) (k+1) (PeriodicTriangulation.fin3_add2_ne_add1 k)).symm
    have he' : (t,j) = (f,k) := (huniq (t,j) ⟨e.2,e.1⟩).trans (huniq (f,k) ⟨rfl,rfl⟩).symm
    have htf : t = f := congrArg Prod.fst he'
    exact Or.inl (htf ▸ ht)
  · obtain ⟨_,_,huniq⟩ := T.edge_two_faces
      (T.tri_adj f (k+2) (k+1) (PeriodicTriangulation.fin3_add2_ne_add1 k))
    have he' : (t,j) = T.oppSpoke (f,k) := (huniq (t,j) ⟨e.2,e.1⟩).trans
      (huniq _ (Dual.opposite T (f,k))).symm
    exact Or.inr (by rw [← (congrArg Prod.fst he' : t = (T.oppSpoke (f,k)).1)]; exact ht)

theorem corner_pair {S : Finset T.F} {u v : T.V} (h : facetEdge T S u v) :
    corner T S u ∧ corner T S v := by
  obtain ⟨t,ht,j,hj⟩ := h
  rcases Sym2.eq_iff.mp hj with e | e
  · exact ⟨⟨t,ht,_,e.1⟩,⟨t,ht,_,e.2⟩⟩
  · exact ⟨⟨t,ht,_,e.2⟩,⟨t,ht,_,e.1⟩⟩

variable {M : Polygon p} {a b : T.V} {q : T.G.Walk a b}

theorem Division.sub (Z : Division M q) : Z.R ⊆ M.old := Z.partition.symm ▸ Finset.subset_union_left

theorem Division.included (Z : Division M q) {v : T.V} (hv : corner T Z.R v) :
    v ∈ M.B.D.inside ∪ M.B.D.boundary := by
  obtain ⟨t,ht,j,rfl⟩ := hv
  exact M.vertices _ (Z.sub ht) _

theorem Division.lateral (Z : Division M q) (hne : a ≠ b) {i : ℕ} (hi : i ≤ Z.len) :
    corner T Z.R (M.B.atIndex (Z.start+i)) := by
  rcases hi.eq_or_lt with h | h
  · have hpos : 0 < Z.len := Nat.pos_of_ne_zero fun h0 => hne (Z.first.symm.trans (by
      simpa [h0] using Z.last))
    have he : Z.start+i = Z.start+(Z.len-1)+1 := by omega
    rw [he]
    exact (corner_pair (Z.arc _ (by omega : Z.len-1 < Z.len))).2
  · exact (corner_pair (Z.arc _ h)).1

theorem Division.cross (Z : Division M q)
    (he : ∀ u v, T.G.Adj u v → s(u,v) ∈ M.edges → facetEdge T M.old u v)
    {u v : T.V} (hu : corner T Z.R u) (hn : u ∉ q.support)
    (hadj : T.G.Adj u v) (hmem : s(u,v) ∈ M.edges) :
    corner T Z.R v ∧ sideEdge T (Z.R : Set T.F) u v := by
  obtain ⟨t,ht,j,hj⟩ := he u v hadj hmem
  rw [Z.partition,Finset.mem_union] at ht
  rcases ht with hr|hl
  · have H : facetEdge T Z.R u v := ⟨t,hr,j,hj⟩
    exact ⟨(corner_pair H).2,facet_side H⟩
  · have H : facetEdge T Z.L u v := ⟨t,hl,j,hj⟩
    exact (hn (Z.overlap u hu (corner_pair H).1)).elim

end
end FixedChart
