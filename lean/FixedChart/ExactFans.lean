-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.NamedRim

@[expose] public section

/-! # The deterministic partition, both fans and the spherical rim
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

open Block
variable {T : PeriodicTriangulation} {p : Patch T}

/-- In a sufficiently long boundary interval the extreme marked vertices
are distinct and the end intervals remain within the prescribed radius. -/
def Marks (B : Frontier p) (S : Finset T.V) (δ : ℝ) : Prop :=
  (∀ v ∈ S, v ∈ B.cycle) ∧
  ∀ s n : ℕ, n < B.cycle.length → 2*(δ*p.R) < (n : ℝ)*p.d →
    ∃ i j, i < j ∧ j ≤ n ∧ B.atIndex (s+i) ∈ S ∧ B.atIndex (s+j) ∈ S ∧
      B.atIndex (s+i) ≠ B.atIndex (s+j) ∧
      (∀ t ≤ n, B.atIndex (s+t) ∈ S → i ≤ t ∧ t ≤ j) ∧
      (∀ t ≤ i, ‖T.pos (B.atIndex (s+t)) - T.pos (B.atIndex s)‖ ≤ δ*p.R) ∧
      (∀ t, j ≤ t → t ≤ n →
        ‖T.pos (B.atIndex (s+t)) - T.pos (B.atIndex (s+n))‖ ≤ δ*p.R)

def choices (S : Finset T.V) :=
  ((S ×ˢ S).filter fun a => a.1 ≠ a.2) ×ˢ (Finset.univ : Finset Bool)

def Certified (M : Polygon p) (S : Finset T.V) (δ h : ℝ) : Prop :=
  (choices S).card ≤ S.card*S.card*2 ∧
  ∃ (H : Halves M) (C : ↥(choices S) → Cap p),
    (∀ e, (C e).color = e.val.2 ∧
      Nonempty (Insertion (cellsOf M H) (C e) e.val.1.1 e.val.1.2)) ∧
    ∀ ω, ω ∉ Collar.diskBad M.B.D (T.pos '' M.B.D.boundary) δ h →
    ∀ η, Extends p ω η → ∀ (l : T.Label) c P, T.IsRimOfLabel η c l P → Exits p P →
    ∀ (g : Excursion M.B.D P) (hg : Deep g),
      let I := (diagramOf M H).regions P g hg
      ∃ (i j : ℕ) (e : ↥(choices S)), i < j ∧ j ≤ I.len ∧
        (∀ t ≤ I.len, I.atPos t ∈ S → i ≤ t ∧ t ≤ j) ∧
        e.val = ((I.atPos i,I.atPos j),c) ∧ NamedRim (C e) ω c g

/-- Lemma 3.2 for a supplied polygon and partition, with arbitrary
edge bound. Each available pair and color gets its own split table
before any sample, extension or piece is specified. -/
theorem explicit_fans (hc : VertexCovered T) (wind : Nonempty (Winding.Index T))
    (hf : ∀ S, FaceTheorem S) (hcrit : ∀ S, RimCriterion S) (hrim : TypicalRims T)
    (M : Polygon p) (S : Finset T.V) {δ h : ℝ} (hδ : 0 < δ)
    (hgap : δ < h/200) (hh : h < 1/1000) (hmesh : p.d < δ*p.R/100)
    (hm : Marks M.B S δ) : Certified M S δ h := by
  obtain ⟨D⟩ := wind
  have par : PlaneParity T := Winding.parity hc D
  have rims := all_rims hrim
  let H : Halves M := fun _ g hg =>
    Classical.choice (Winding.crosscut D M g.w (proper_piece M g hg))
  let A := diagramOf M H
  let U := cellsOf M H
  have each (e : ↥(choices S)) :
      ∃ C : Cap p, C.color = e.val.2 ∧ Nonempty (Insertion U C e.val.1.1 e.val.1.2) := by
    obtain ⟨hxy,hne⟩ := Finset.mem_filter.mp (Finset.mem_product.mp e.property).1
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
    have hx' := (M.B.on _).mpr (hm.1 _ hx)
    have hy' := (M.B.on _).mpr (hm.1 _ hy)
    exact insert_of_table U (M.cone.table M.vertices hx' hy' hne) hx' hy' e.val.2
  choose C hC using each
  refine ⟨?_,H,C,hC,?_⟩
  · unfold choices
    rw [Finset.card_product,Finset.card_univ,Fintype.card_bool]
    exact Nat.mul_le_mul_right 2 ((Finset.card_filter_le _ _).trans_eq (Finset.card_product _ _))
  intro ω hw η he l c P hP hout g hg
  let I := A.regions P g hg
  have G : Good M.B.D ω η δ h := ⟨he,hh,hδ,hgap,hmesh,hw⟩
  have hlong := I.long hc par rims hP hout hg G
  obtain ⟨i,j,hij,hj,hiS,hjS,hne,hext,hia,hjb⟩ := hm.2 I.start I.len I.shortTurn hlong
  let e : ↥(choices S) := ⟨((I.atPos i,I.atPos j),c),Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hiS,hjS⟩,hne⟩,Finset.mem_univ _⟩⟩
  obtain ⟨hcol,⟨J⟩⟩ := hC e
  obtain ⟨R⟩ := J.region hg hij hj rfl rfl
  obtain ⟨F,Z,hz,htg⟩ := recover_cycle (hf _) (hcrit _) J.copy hg he hcol
    (fun _ ht => g.mono hP ht) R hij hj
  refine ⟨i,j,e,hij,hj,hext,rfl,named_trace hc par rims hP hout hg G F Z hz htg ?_ ?_⟩
  · apply I.from_start (F.source.trans (hij.le.trans hj))
    intro t ht
    rw [← I.first]
    exact hia t (ht.trans F.source)
  · apply I.from_end F.last
    intro t ht ht'
    rw [← I.last]
    exact hjb t (F.target.trans ht) ht'

/-- The boundary marks can be fixed with a cardinal bound independent
of the coloring, the weights and the particular polygon. -/
theorem marks_exist (hc : VertexCovered T) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ p : Patch T, p.d = T.dMax → r < p.R →
      ∀ B : Frontier p, ∃ S, S.card ≤ n ∧ Marks B S δ := by
  obtain ⟨C,hC,hL⟩ := cycle_length hc
  obtain ⟨n,r,hr,hmark⟩ := cycle_partition T C T.dMax δ hC le_rfl hδ
  refine ⟨n,max r (400*T.dMax),hr.trans_le (le_max_left _ _),?_⟩
  intro p hd hp B
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hp
  obtain ⟨S,hS,hsub,_,hs⟩ := hmark p.R ha _ B.simple (hL _ hd hb B)
  refine ⟨S,hS,hsub,fun s m hlen hlong => ?_⟩
  rw [hd] at hlong
  obtain ⟨i,j,hij,hj,hiS,hjS,hne,_,_,hext,hia,hjb⟩ := hs s m hlen hlong
  exact ⟨i,j,hij,hj,hiS,hjS,hne,hext,hia,hjb⟩

end
end FixedChart
