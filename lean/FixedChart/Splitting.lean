-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Cone

@[expose] public section

/-! # Oriented triangle tables for an elementary vertex split
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Splitting

open SimpleGraph

variable {V F : Type}

/-- The directed edges are indexed by face and opposite corner. -/
def side (v : F → Fin 3 → V) (d : F × Fin 3) := (v d.1 (d.2+1), v d.1 (d.2+2))

def Near (v : F → Fin 3 → V) (s t : F) : Prop :=
  ∃ i j : Fin 3, side v (s,i) = (side v (t,j)).swap

def Complete (v : F → Fin 3 → V) : Prop :=
  ∀ d, ∃ e, side v e = (side v d).swap

def Joined (v : F → Fin 3 → V) : Prop :=
  ∀ s t, Relation.ReflTransGen (Near v) s t

/-- The sphere link changes from one fan to the other only at x and y,
as read on the darts issuing from the old apex a. -/
structure Plan (S : FiniteSphericalTriangulation) where
  a : S.V
  x : S.V
  y : S.V
  ax : S.G.Adj a x
  ay : S.G.Adj a y
  xy : x ≠ y
  flag : S.F → Bool
  turns : ∀ d : S.F × Fin 3, (side S.verts d).1 = a →
    let z := (side S.verts d).2
    let b := flag d.1
    let c := flag (S.oppSpoke d).1
    (z = x ∧ b = true ∧ c = false) ∨
    (z = y ∧ b = false ∧ c = true) ∨
    (z ≠ x ∧ z ≠ y ∧ b = c)

namespace Plan
variable {S : FiniteSphericalTriangulation} (D : Plan S)

def hub (b : Bool) : S.V ⊕ Unit := if b then Sum.inl D.a else Sum.inr ()

def collapse : S.V ⊕ Unit → S.V := Sum.elim id (fun _ => D.a)

def lift (b : Bool) (z : S.V) : S.V ⊕ Unit :=
  if z = D.a then D.hub b else Sum.inl z

def verts : S.F ⊕ Bool → Fin 3 → S.V ⊕ Unit
  | .inl t => D.lift (D.flag t) ∘ S.verts t
  | .inr true => ![D.hub true, D.hub false, Sum.inl D.x]
  | .inr false => ![D.hub true, Sum.inl D.y, D.hub false]

@[simp] theorem collapse_hub (b : Bool) : D.collapse (D.hub b) = D.a := by
  cases b <;> rfl

@[simp] theorem collapse_lift (b : Bool) (z : S.V) : D.collapse (D.lift b z) = z := by
  by_cases hz : z = D.a
  · simp [lift,hz]
  · simp [lift,hz,collapse]

@[simp] theorem collapse_old (t : S.F) (j : Fin 3) :
    D.collapse (D.verts (.inl t) j) = S.verts t j := D.collapse_lift _ _

theorem old_side (d : S.F × Fin 3) :
    side D.verts (.inl d.1,d.2) =
      Prod.map (D.lift (D.flag d.1)) (D.lift (D.flag d.1)) (side S.verts d) := rfl

theorem opp (d : S.F × Fin 3) :
    side S.verts (S.oppSpoke d) = (side S.verts d).swap :=
  Prod.ext (S.oppSpoke_verts_1 d.1 d.2) (S.oppSpoke_verts_2 d.1 d.2)

end Plan
end Splitting
end
end FixedChart
