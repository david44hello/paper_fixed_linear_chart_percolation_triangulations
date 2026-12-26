-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Insertion

@[expose] public section

/-! # The order of triangles next to a split vertex
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Block
variable {S : FiniteSphericalTriangulation} {U : Set S.F} {h : S.V} {N : ℕ}

theorem rev_side {t u : S.F} {j k : Fin 3} {a b : S.V}
    (ht : side S a b t j) (hu : side S b a u k) : (S.oppSpoke (t,j)).1 = u := by
  exact (S.oriented_edge_unique
    ((S.oppSpoke_verts_1 t j).trans (ht.1.trans hu.2.symm))
    ((S.oppSpoke_verts_2 t j).trans (ht.2.trans hu.1.symm))).1

theorem outside_of_side {t : S.F} {j : Fin 3} {a b : S.V}
    (ht : side S a b t j) (hb : boundary S U a b) : (S.oppSpoke (t,j)).1 ∉ U := by
  obtain ⟨u,k,hu,_,hout⟩ := hb
  obtain ⟨rfl,rfl⟩ := S.oriented_edge_unique (ht.2.trans hu.2.symm) (ht.1.trans hu.1.symm)
  exact hout

theorem side_adj {t : S.F} {j : Fin 3} {a b : S.V} (ht : side S a b t j) : S.G.Adj a b := by
  rw [← ht.1, ← ht.2]
  exact S.verts_adj _ _ _ (by fin_cases j <;> decide)

/-- Make the sweep by following successive opposite spokes. The label
zero is the first exterior triangle. -/
def sweep_chain (v : ℕ → S.V) (f : ℕ → S.F) (b : Bool) (j k : Fin 3) (tip : S.F)
    (h0 : if b then boundary S U h (v 0) else boundary S U (v 0) h)
    (hlast : f N = tip)
    (hstep : ∀ i ≤ N, if b then side S h (v i) (f i) j else side S (v i) h (f i) j)
    (hback : ∀ i < N, if b then side S (v (i+1)) h (f i) k else side S h (v (i+1)) (f i) k) :
    Sweep S h U v N tip b where
  cell := fun i => Nat.casesOn i (S.oppSpoke (f 0,j)).1 f
  start := by
    have hst := hstep 0 (Nat.zero_le _)
    change (S.oppSpoke (f 0,j)).1 ∉ U
    cases b <;> exact outside_of_side hst h0
  last := hlast
  edge := by
    intro i hi
    refine ⟨j,hstep i hi,?_⟩
    cases i with
    | zero => rfl
    | succ i =>
      have hst := hstep (i+1) hi
      have hp := hback i hi
      change (S.oppSpoke (f (i+1),j)).1 = f i
      cases b <;> exact rev_side hst hp

end Block

end
end FixedChart
