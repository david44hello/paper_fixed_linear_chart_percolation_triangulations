-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.CutUnique
public import FixedChart.EdgeTag

@[expose] public section

/-! # The directed core edges of each separate visit
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open RingCount
open _root_.FixedChart.Count
variable {T : PeriodicTriangulation} {p : Patch T} {D : FixedChart.Disk p}
  {P : List T.V} {η ω : T.V → Bool} {l : T.Label} {c : Bool}

theorem plane_edge (hr : T.IsRimOfLabel η c l P) (t : T.F) (j : Fin 3) :
    planeBit T l t j ↔ OnEdge (T := T) P (T.triVerts t (j+2)) (T.triVerts t (j+1)) := by
  constructor
  · rintro ⟨ht,hj,hj'⟩
    obtain ⟨i,k,ha,hb⟩ := hr.2.2.2.2 t ⟨ht,j,hj,hj'⟩
    obtain ⟨u,q,hx,hy,_,hq,_⟩ := hr.2.2.2.1 i
    have hadj := (hr.2.1.2.2 i).symm
    obtain ⟨_,_,huniq⟩ := T.edge_two_faces hadj
    have huq : (u,q) = (t,k) := (huniq (u,q) ⟨hy,hx⟩).trans (huniq (t,k) ⟨hb,ha⟩).symm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj huq
    let A := Finset.univ.filter fun d : Fin 3 => T.dualEdgeOfSpoke (u,d) ∈ l.1
    have hn : A.Nonempty := by
      obtain ⟨d,hd⟩ := ht
      exact ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd⟩⟩
    have hc : A.card = 2 := (hr.1.1.2.2.1 u).resolve_left (Finset.card_ne_zero.mpr hn)
    obtain ⟨b,hb'⟩ := Finset.card_eq_one.mp (show (Finset.univ \ A).card = 1 by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),hc]; decide)
    have H (d) (hm : T.dualEdgeOfSpoke (u,d) ∉ l.1) : d = b := by
      apply Finset.mem_singleton.mp
      rw [← hb']
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => hm (Finset.mem_filter.mp h).2⟩
    rw [(H j hj).trans (H _ hq).symm]
    exact ⟨i,ha.symm,hb.symm⟩
  · rintro ⟨i,hx,hy⟩
    obtain ⟨u,k,ha,hb,ht,hk,hk'⟩ := hr.2.2.2.1 i
    obtain ⟨_,_,huniq⟩ := T.edge_two_faces (hr.2.1.2.2 i).symm
    have he : (u,k) = (t,j) := (huniq (u,k) ⟨hb,ha⟩).trans
      (huniq (t,j) ⟨hy.symm,hx.symm⟩).symm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨ht,hk,hk'⟩

def draws (C : Cap p) (ω : T.V → Bool) (g : Excursion D P) : Prop :=
  ∃ L : SphereLabel C.sphere, L ∈ C.sphere.labelsOf (C.spins ω) ∧
    ∀ (t : ↥p.w.support) (j : Fin 3),
      sphereBit C.sphere L (C.face t).val j ↔
        UsesStep g.w.support (T.triVerts t.val (j+2)) (T.triVerts t.val (j+1))

/-- A geometric statement per single piece, independent of weights outside
the disk and of how all the other pieces are recovered. -/
def DrawsAll (D : FixedChart.Disk p) {m : ℕ} (C : Fin m → Cap p) (ω : T.V → Bool) : Prop :=
  ∀ η, Extends p ω η → ∀ (l : T.Label) c P, T.IsRimOfLabel η c l P → Exits p P →
    ∀ g : Excursion D P, Deep g → ∃ i, draws (C i) ω g

/-- Every simple cut arc that reaches the core can be recovered on a
member of a fixed finite list. -/
def SinglePiece (T : PeriodicTriangulation) : Prop :=
  ∀ δ h : ℝ, 0 < δ → δ < h/200 → h < 1/1000 →
    ∃ (M : ℕ) (R : ℝ), 0 < R ∧ ∀ p : Patch T, p.d = T.dMax → R < p.R →
      ∃ (D : FixedChart.Disk p) (n : ℕ), n ≤ M ∧ ∃ C : Fin n → Cap p,
        ∀ ω, ω ∉ Collar.bad p δ h → DrawsAll D C ω

end
end FixedChart
