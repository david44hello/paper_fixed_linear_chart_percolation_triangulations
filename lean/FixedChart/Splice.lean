-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Marked
public import FixedChart.List
public import FixedChart.SubgraphPrefix

@[expose] public section

/-! # Transport of the disk across the split vertex
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open Block SimpleGraph
open scoped Sym2
open _root_.FixedChart.Count

variable {T : PeriodicTriangulation} {p : Patch T} {B : Frontier p}

/-- Primal edges retained on the disk, and vertices in each right part.
A path leaving that part in the disk must first touch the crosscut. -/
structure Diagram (B : Frontier p) where
  edges : Set (Sym2 T.V)
  lifts : ∀ v u, v ∈ B.D.inside → T.G.Adj v u → s(v,u) ∈ edges
  regions : Sides B
  right : ∀ P (g : Excursion B.D P), Deep g → Set T.V
  included : ∀ P g hg, right P g hg ⊆ B.D.inside ∪ B.D.boundary
  lateral : ∀ P g hg i, i ≤ (regions P g hg).len → (regions P g hg).atPos i ∈ right P g hg
  cross : ∀ P g hg, ∀ u ∈ right P g hg, u ∉ g.w.support → ∀ v,
    T.G.Adj u v → s(u,v) ∈ edges →
      v ∈ right P g hg ∧ sideEdge T (regions P g hg).side.cells u v

namespace Cap

variable (C : Cap p)
def hub (b : Bool) := C.vertex.symm (Sum.inr b)

def up (v : T.V) :=
  if hv : v ∈ C.retained then C.vertex.symm (Sum.inl ⟨v,hv⟩) else C.hub true

def down (a : T.V) (v : C.sphere.V) : T.V :=
  Sum.elim Subtype.val (fun _ => a) (C.vertex v)

theorem vertex_hub (b : Bool) : C.vertex (C.hub b) = Sum.inr b := C.vertex.apply_symm_apply _
theorem hubs_ne : C.hub true ≠ C.hub false := by
  simp [hub]

theorem spin_hub (ω : T.V → Bool) (b : Bool) :
    C.spins ω (C.hub b) = if b then C.color else !C.color := by
  simp [spins,prescribe,vertex_hub]

theorem vertex_up {v : T.V} (hv : v ∈ C.retained) :
    C.vertex (C.up v) = Sum.inl ⟨v,hv⟩ := by simp [up,hv]

theorem identifies_up {v : T.V} (hv : v ∈ C.retained) :
    C.identifies (C.up v) v := ⟨⟨_,hv⟩,rfl,C.vertex_up hv⟩

theorem spin_up (ω : T.V → Bool) {v : T.V} (hv : v ∈ C.retained) :
    C.spins ω (C.up v) = ω v := by simp [spins,prescribe,C.vertex_up hv]

theorem up_ne {v : T.V} (hv : v ∈ C.retained) (b : Bool) : C.up v ≠ C.hub b := by
  intro h
  have := congrArg C.vertex h
  simp [C.vertex_up hv,vertex_hub] at this

theorem down_up (a : T.V) {v : T.V} (hv : v ∈ C.retained) : C.down a (C.up v) = v := by
  simp [down,C.vertex_up hv]

theorem up_inj {x y : T.V} (hx : x ∈ C.retained) (hy : y ∈ C.retained)
    (h : C.up x = C.up y) : x = y := by
  simpa only [C.down_up x hx,C.down_up x hy] using congrArg (C.down x) h

theorem down_spec (a : T.V) {v : C.sphere.V} (h : v ≠ C.hub true) (h' : v ≠ C.hub false) :
    C.down a v ∈ C.retained ∧ C.up (C.down a v) = v := by
  cases heq : C.vertex v with
  | inl u =>
    have hd : C.down a v = u.val := by simp [down,heq]
    rw [hd]
    exact ⟨u.property,C.vertex.injective ((C.vertex_up u.property).trans heq.symm)⟩
  | inr b =>
    have he : v = C.hub b := C.vertex.injective (heq.trans (C.vertex_hub b).symm)
    cases b <;> contradiction

end Cap

/-- An uncolored copy of the original disk. The edge condition concerns
exactly edges with two ordinary endpoints. -/
structure Copy (A : Diagram B) (C : Cap p) : Prop where
  vertices : ∀ v, v ∈ C.retained ↔ v ∈ B.D.inside ∪ B.D.boundary
  edges : ∀ x ∈ C.retained, ∀ y ∈ C.retained,
    C.sphere.G.Adj (C.up x) (C.up y) ↔ T.G.Adj x y ∧ s(x,y) ∈ A.edges

variable {P : List T.V} {g : Excursion B.D P}

def hubBoundary (C : Cap p) (g : Excursion B.D P) (u v : C.sphere.V) :=
  (u = C.hub true ∧ v = C.up g.a) ∨ (u = C.up g.b ∧ v = C.hub true) ∨
  ∃ x y, UsesStep g.w.support x y ∧ C.up x = u ∧ C.up y = v

/-- Incidences of a closed region at a pair of fans. No block,
coloring or rim occurs in this description. -/
structure FanRegion (I : Sector B g) (C : Cap p) (i j : ℕ) where
  edgeA : C.sphere.G.Adj (C.hub true) (C.up g.a)
  edgeB : C.sphere.G.Adj (C.up g.b) (C.hub true)
  mark : Mark C.sphere (C.hub true) (C.hub false)
  U : Set C.sphere.F
  marked : mark.t ∈ U
  rim : ∀ u v, hubBoundary C g u v ↔ boundary C.sphere U u v
  start : Sweep C.sphere (C.hub true) U (fun k => C.up (I.atPos k)) i mark.t true
  finish : Sweep C.sphere (C.hub true) U (fun k => C.up (I.atPos (I.len-k))) (I.len-j)
    (C.sphere.oppSpoke (mark.t,mark.j)).1 false
  inherited : ∀ x ∈ C.retained, ∀ y ∈ C.retained, ∀ t ∈ U, ∀ k,
    side C.sphere (C.up x) (C.up y) t k → sideEdge T I.side.cells x y

/-- Uniform split of the star of the cone vertex. The split data
are independent of the spins and of the path inside the disk. -/
structure Fission (A : Diagram B) (x y : T.V) (c : Bool) where
  C : Cap p
  color : C.color = c
  copy : Copy A C
  sector : ∀ P (g : Excursion B.D P) (hg : Deep g), let I := A.regions P g hg
    ∀ i j, i < j → j ≤ I.len → I.atPos i = x → I.atPos j = y →
      Nonempty (FanRegion I C i j)

end
end FixedChart
