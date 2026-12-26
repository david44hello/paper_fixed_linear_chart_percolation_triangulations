-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Defs
public import FixedChart.Wall
public import CriticalCharts.Scaling
public import CriticalCharts.Support

@[expose] public section

/-! # A finite strip with two widely separated tags on one label
Version 1. -/

open PercolationRSW CriticalCharts
open scoped Classical

namespace FixedChart
noncomputable section

def up (k : ℕ) : reference.F := (((k : ℤ), 0),false)

def row (N : ℕ) (ω : reference.V → Bool) : Prop :=
  ∀ i : ℕ, i ≤ N+1 → ∀ j : ℤ, -1 ≤ j → j ≤ 1 → ω ((i : ℤ), j) = decide (j ≤ 0)

private def stripFace (i : ℕ) (y : ℤ) (b : Bool) : reference.F :=
  (((i : ℤ), y), b)

private theorem strip_opp_of_sides {T : PeriodicTriangulation}
    {d e : T.F × Fin 3}
    (h₁ : T.triVerts e.1 (e.2 + 1) = T.triVerts d.1 (d.2 + 2))
    (h₂ : T.triVerts e.1 (e.2 + 2) = T.triVerts d.1 (d.2 + 1)) :
    T.oppSpoke d = e :=
  ((Classical.choose_spec (T.edge_two_faces (T.tri_adj d.1 (d.2 + 2) (d.2 + 1)
    (PeriodicTriangulation.fin3_add2_ne_add1 d.2)))).2 e ⟨h₁, h₂⟩).symm

private theorem strip_diagonal (i : ℕ) (y : ℤ) :
    reference.oppSpoke (stripFace i y false, 0) = (stripFace i y true, 0) := by
  apply strip_opp_of_sides
  · change hexTriVerts (((i : ℤ), y), true) 1 =
      hexTriVerts (((i : ℤ), y), false) 2
    rfl
  · change hexTriVerts (((i : ℤ), y), true) 2 =
      hexTriVerts (((i : ℤ), y), false) 1
    rfl

private theorem strip_right (i : ℕ) (y : ℤ) :
    reference.oppSpoke (stripFace i y true, 1) = (stripFace (i+1) y false, 1) := by
  have hi : ((i+1 : ℕ) : ℤ) = (i : ℤ) + 1 := by omega
  apply strip_opp_of_sides
  · change (((i+1 : ℕ) : ℤ), y + 1) = ((i : ℤ) + 1, y + 1)
    exact Prod.ext hi rfl
  · change (((i+1 : ℕ) : ℤ), y) = ((i : ℤ) + 1, y)
    exact Prod.ext hi rfl

private theorem strip_below (i : ℕ) :
    reference.oppSpoke (up i, 2) = (stripFace i (-1) true, 2) := by
  have hy : (-1 : ℤ) + 1 = 0 := by decide
  apply strip_opp_of_sides
  · change ((i : ℤ) + 1, (-1 : ℤ) + 1) = ((i : ℤ) + 1, (0 : ℤ))
    exact Prod.ext rfl hy
  · change ((i : ℤ), (-1 : ℤ) + 1) = ((i : ℤ), (0 : ℤ))
    exact Prod.ext rfl hy

/-- The upper strip has two successive occupied edges in each cell.
Both triangles of the lower strip are black. -/
private theorem strip_data {N : ℕ} {ω : reference.V → Bool} (hp : row N ω)
    (i : ℕ) (hi : i ≤ N) :
    reference.dualEdgeOfSpoke (up i, 0) ∈ reference.occupiedDualEdges ω ∧
    reference.dualEdgeOfSpoke (stripFace i 0 true, 1) ∈ reference.occupiedDualEdges ω ∧
    ∀ (b : Bool) (k : Fin 3), ω (reference.triVerts (stripFace i (-1) b) k) = true := by
  have col (a : ℕ) (ha : a ≤ N+1) :
      ω ((a : ℤ), -1) = true ∧ ω ((a : ℤ), 0) = true ∧ ω ((a : ℤ), 1) = false :=
    ⟨hp a ha (-1) (by decide) (by decide),
      hp a ha 0 (by decide) (by decide),
      hp a ha 1 (by decide) (by decide)⟩
  obtain ⟨hm, hz, ho⟩ := col i (by omega)
  have hc := col (i+1) (by omega)
  rw [show ((i+1 : ℕ) : ℤ) = (i : ℤ) + 1 by omega] at hc
  obtain ⟨hm', hz', ho'⟩ := hc
  refine ⟨(BulkTransport.Dual.occupied_iff reference ω (up i, 0)).mpr ?_,
    (BulkTransport.Dual.occupied_iff reference ω (stripFace i 0 true, 1)).mpr ?_, ?_⟩
  · change ω ((i : ℤ) + 1, 0) ≠ ω ((i : ℤ), 1)
    rw [hz', ho]
    decide
  · change ω ((i : ℤ) + 1, 0) ≠ ω ((i : ℤ) + 1, 1)
    rw [hz', ho']
    decide
  · intro b k
    change ω (hexTriVerts (((i : ℤ), -1), b) k) = true
    cases b <;> fin_cases k
    · exact hm
    · exact hm'
    · exact hz
    · exact hz'
    · exact hz
    · exact hm'

private theorem strip_wall_step {T : PeriodicTriangulation} {ω : T.V → Bool}
    {l : T.Label} {t u : T.F} {j k : Fin 3}
    (ha : T.IsActiveLabel ω l) (ht : T.vertexOnDualSet l.1 t)
    (hop : T.oppSpoke (t, j) = (u, k))
    (ho : T.dualEdgeOfSpoke (t, j) ∈ T.occupiedDualEdges ω) :
    T.vertexOnDualSet l.1 u := by
  have he := BulkTransport.Dual.all_occupied ha ht j ho
  rw [← BulkTransport.Dual.edge_flip T (t, j), hop] at he
  exact ⟨k, he⟩

/-- A path through the lower strip in the dual graph with the wall removed. -/
private theorem strip_path {N : ℕ} {L : Finset (Sym2 reference.F)}
    (hoff : ∀ i : ℕ, i ≤ N → ∀ b : Bool,
      ¬ reference.vertexOnDualSet L (stripFace i (-1) b))
    (n : ℕ) (hn : n ≤ N) :
    (reference.dualGraph.induce {t : reference.F | ¬ reference.vertexOnDualSet L t}).Reachable
      ⟨stripFace 0 (-1) true, hoff 0 (Nat.zero_le N) true⟩
      ⟨stripFace n (-1) true, hoff n hn true⟩ := by
  let G := reference.dualGraph.induce
    {t : reference.F | ¬ reference.vertexOnDualSet L t}
  let v (i : ℕ) (hi : i ≤ N) (b : Bool) :
      {t : reference.F // ¬ reference.vertexOnDualSet L t} :=
    ⟨stripFace i (-1) b, hoff i hi b⟩
  induction n with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ i ih =>
    have hi : i ≤ N := by omega
    have h₁ : G.Adj (v i hi true) (v (i+1) hn false) :=
      ⟨1, congrArg Prod.fst (strip_right i (-1))⟩
    have h₂ : G.Adj (v (i+1) hn false) (v (i+1) hn true) :=
      ⟨0, congrArg Prod.fst (strip_diagonal (i+1) (-1))⟩
    exact ((ih hi).trans h₁.reachable).trans h₂.reachable

theorem two_tags (N : ℕ) (ω : reference.V → Bool) (hp : row N ω)
    (hw : FiniteWalls reference ω) :
    ∃ l : reference.Label, reference.IsActiveLabel ω l ∧
      (∃ t : reference.F, ¬ reference.vertexOnDualSet l.1 t ∧ ∃ j : Fin 3, (t,j) ∈ l.2) ∧
      planeBit reference l (up 0) 2 ∧ planeBit reference l (up N) 2 := by
  have h0 := Nat.zero_le N
  obtain ⟨L, hc, hocc, hstart⟩ := hw _ (strip_data hp 0 h0).1
  have hoff (i : ℕ) (hi : i ≤ N) (b : Bool) :
      ¬ reference.vertexOnDualSet L (stripFace i (-1) b) := by
    rintro ⟨j, hj⟩
    have hblack := (strip_data hp i hi).2.2 b
    have hne := (BulkTransport.Dual.occupied_iff reference ω
      (stripFace i (-1) b, j)).mp (hocc _ hj)
    exact hne ((hblack (j+1)).trans (hblack (j+2)).symm)
  have hflip (i : ℕ) :
      reference.dualEdgeOfSpoke (stripFace i (-1) true, 2) =
        reference.dualEdgeOfSpoke (up i, 2) := by
    have he := BulkTransport.Dual.edge_flip reference (up i, 2)
    rw [strip_below i] at he
    exact he
  have hmiss (i : ℕ) (hi : i ≤ N) :
      reference.dualEdgeOfSpoke (up i, 2) ∉ L := by
    rw [← hflip i]
    exact fun he => hoff i hi true ⟨2, he⟩
  let l : reference.Label :=
    (L, {d | reference.spokeInSameComp L (up 0, 2) d})
  have ha : reference.IsActiveLabel ω l :=
    ⟨hc, hocc, (up 0, 2), hmiss 0 h0, rfl⟩
  have hwall (i : ℕ) (hi : i ≤ N) :
      reference.vertexOnDualSet L (up i) := by
    induction i with
    | zero => exact ⟨0, hstart⟩
    | succ i ih =>
      have hle : i ≤ N := by omega
      obtain ⟨hd, hr, _⟩ := strip_data hp i hle
      have hmid := strip_wall_step ha (ih hle) (strip_diagonal i 0) hd
      exact strip_wall_step ha hmid (strip_right i 0) hr
  have hend (i : ℕ) :
      stripFace i (-1) true = (reference.oppSpoke (up i, 2)).1 :=
    (congrArg Prod.fst (strip_below i)).symm
  have htag (i : ℕ) (hi : i ≤ N) : planeBit reference l (up i) 2 := by
    refine ⟨hwall i hi, hmiss i hi, ?_⟩
    change reference.spokeInSameComp L (up 0, 2) (up i, 2)
    exact ⟨hmiss 0 h0, hmiss i hi, Or.inr
      ⟨stripFace 0 (-1) true, stripFace i (-1) true,
        hoff 0 h0 true, hoff i hi true,
        Or.inr (hend 0), Or.inr (hend i), strip_path hoff i hi⟩⟩
  refine ⟨l, ha, ?_, htag 0 h0, htag N le_rfl⟩
  refine ⟨stripFace 0 (-1) true, hoff 0 h0 true, 2, ?_⟩
  change reference.spokeInSameComp L (up 0, 2) (stripFace 0 (-1) true, 2)
  exact ⟨hmiss 0 h0, fun he => hoff 0 h0 true ⟨2, he⟩, Or.inl (hflip 0).symm⟩

end
end FixedChart
