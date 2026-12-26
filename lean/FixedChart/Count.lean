-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import PercolationRSW.Menger

@[expose] public section

/-!
# Counting crossings by vertex separators

The finite graph and exponential tail estimates of Lemma 4.1.
Version 1.
-/

set_option autoImplicit false

open MeasureTheory SimpleGraph
open PercolationRSW.Menger (PathFromTo HasDisjointPaths)
open scoped Classical

namespace FixedChart
noncomputable section
namespace Count

/-! ## Maximum disjoint paths and minimum separators -/

variable {V : Type*} {G : SimpleGraph V} {X Y S : Set V}

/-- A vertex separator may contain vertices of either terminal set. -/
def IsSeparator (G : SimpleGraph V) (X Y S : Set V) : Prop :=
  ∀ P : PathFromTo G X Y, ∃ v ∈ P.walk.support, v ∈ S

section FiniteGraph

variable [Finite V]

/-- Each member of a disjoint family uses a different separator vertex. -/
theorem IsSeparator.card_le (hS : IsSeparator G X Y S) {k : ℕ}
    (hk : HasDisjointPaths G X Y k) : k ≤ S.ncard := by
  obtain ⟨P, hP⟩ := hk
  have hit : ∀ i : Fin k, ∃ v : ↥S, v.val ∈ (P i).walk.support := by
    intro i
    obtain ⟨v, hv, hvS⟩ := hS (P i)
    exact ⟨⟨v, hvS⟩, hv⟩
  choose v hv using hit
  have hinj : Function.Injective v := by
    intro i j hij
    by_contra hne
    have hi := hv i
    rw [hij] at hi
    exact Set.disjoint_left.mp (hP hne) hi (hv j)
  have hcard := Nat.card_le_card_of_injective v hinj
  rw [Nat.card_fin, Nat.card_coe_set_eq] at hcard
  exact hcard

/-- Menger's theorem applied at the least possible separator size. -/
theorem exists_packing_separator (G : SimpleGraph V) (X Y : Set V) :
    ∃ k : ℕ, HasDisjointPaths G X Y k ∧
      ∃ S : Set V, IsSeparator G X Y S ∧ S.ncard = k := by
  classical
  have hex : ∃ k : ℕ, ∃ S : Set V, IsSeparator G X Y S ∧ S.ncard = k := by
    refine ⟨(Set.univ : Set V).ncard, Set.univ, ?_, rfl⟩
    intro P
    exact ⟨P.first, Walk.start_mem_support _, Set.mem_univ _⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  apply PercolationRSW.Menger.exists_disjointPaths G X Y inferInstance
  intro S hS
  exact Nat.find_min' hex ⟨S, hS, rfl⟩

/-- The maximum number of mutually vertex-disjoint paths from `X` to `Y`. -/
def maxDisjointPaths (G : SimpleGraph V) (X Y : Set V) : ℕ :=
  (exists_packing_separator G X Y).choose

theorem hasDisjointPaths_max (G : SimpleGraph V) (X Y : Set V) :
    HasDisjointPaths G X Y (maxDisjointPaths G X Y) :=
  (exists_packing_separator G X Y).choose_spec.1

/-- A separator whose cardinality is exactly the maximum packing size. -/
theorem exists_separator (G : SimpleGraph V) (X Y : Set V) :
    ∃ S : Set V, IsSeparator G X Y S ∧ S.ncard = maxDisjointPaths G X Y :=
  (exists_packing_separator G X Y).choose_spec.2

theorem maxDisjointPaths_le_of_separator (hS : IsSeparator G X Y S) :
    maxDisjointPaths G X Y ≤ S.ncard :=
  hS.card_le (hasDisjointPaths_max G X Y)

/-- This equivalence identifies the events used in disjoint crossing bounds. -/
theorem hasDisjointPaths_iff_le_max {k : ℕ} :
    HasDisjointPaths G X Y k ↔ k ≤ maxDisjointPaths G X Y := by
  constructor
  · intro hk
    obtain ⟨S, hS, hcard⟩ := exists_separator G X Y
    exact (hS.card_le hk).trans_eq hcard
  · intro hk
    obtain ⟨P, hP⟩ := hasDisjointPaths_max G X Y
    refine ⟨fun i => P (Fin.castLE hk i), ?_⟩
    intro i j hij
    exact hP ((Fin.castLE_injective hk).ne hij)

theorem lt_maxDisjointPaths_iff {n : ℕ} :
    n < maxDisjointPaths G X Y ↔ HasDisjointPaths G X Y (n + 1) := by
  rw [hasDisjointPaths_iff_le_max]
  omega

end FiniteGraph

/-! ## Crossing witnesses inside a walk or an excursion -/

/-- The vertices in `U` support a walk between the two terminal sets.
For an excursion, `U` can consist of its vertices in the finite
monochromatic graph. -/
def Crosses (G : SimpleGraph V) (X Y U : Set V) : Prop :=
  ∃ x ∈ X, ∃ y ∈ Y, ∃ w : G.Walk x y, ∀ z ∈ w.support, z ∈ U

theorem Crosses.of_path {U : Set V} (P : PathFromTo G X Y)
    (hP : ∀ z ∈ P.walk.support, z ∈ U) : Crosses G X Y U :=
  ⟨P.first, P.first_mem, P.last, P.last_mem, P.walk, hP⟩

/-- A walk visiting both terminal sets contains a crossing in its support,
in either order of the visits. -/
theorem Crosses.of_visits {a b : V} (w : G.Walk a b)
    (hX : ∃ x ∈ w.support, x ∈ X)
    (hY : ∃ y ∈ w.support, y ∈ Y) :
    Crosses G X Y {z | z ∈ w.support} := by
  classical
  obtain ⟨x, hx, hxX⟩ := hX
  obtain ⟨y, hy, hyY⟩ := hY
  refine ⟨x, hxX, y, hyY,
    (w.takeUntil x hx).reverse.append (w.takeUntil y hy), ?_⟩
  intro z hz
  rw [Walk.mem_support_append_iff] at hz
  rcases hz with hz | hz
  · rw [Walk.support_reverse, List.mem_reverse] at hz
    exact Walk.support_takeUntil_subset_support _ _ hz
  · exact Walk.support_takeUntil_subset_support _ _ hz

/-- Loop erasure extends the path separator property to arbitrary walks. -/
theorem IsSeparator.meets_walk (hS : IsSeparator G X Y S)
    {a b : V} (ha : a ∈ X) (hb : b ∈ Y) (w : G.Walk a b) :
    ∃ v ∈ w.support, v ∈ S := by
  classical
  obtain ⟨v, hv, hvS⟩ :=
    hS ⟨a, b, w.bypass, w.bypass_isPath, ha, hb⟩
  exact ⟨v, w.support_bypass_subset_support hv, hvS⟩

theorem IsSeparator.meets (hS : IsSeparator G X Y S)
    {U : Set V} (hU : Crosses G X Y U) :
    ∃ v ∈ S, v ∈ U := by
  obtain ⟨x, hx, y, hy, w, hw⟩ := hU
  obtain ⟨v, hv, hvS⟩ := hS.meets_walk hx hy w
  exact ⟨v, hvS, hw v hv⟩

/-! ## Counting a finite family of crossings -/

section Counting

variable [Finite V] {ι : Type*} [Finite ι] {Δ : ℕ}

/-- Charge one separator vertex and one of its `Δ` slots to each index.
The slot is required only at vertices belonging to the indexed set.
Repeated visits by a single excursion cause no difficulty. -/
theorem card_le_of_slots (U : ι → Set V)
    (hcross : ∀ i, Crosses G X Y (U i))
    (slot : ∀ (i : ι) (v : V), v ∈ U i → Fin Δ)
    (hdistinct : ∀ (i j : ι) (v : V) (hi : v ∈ U i) (hj : v ∈ U j),
      slot i v hi = slot j v hj → i = j) :
    Nat.card ι ≤ Δ * maxDisjointPaths G X Y := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_separator G X Y
  have hcode : ∀ i : ι, ∃ p : Fin Δ × ↥S,
      ∃ h : p.2.val ∈ U i, slot i p.2.val h = p.1 := by
    intro i
    obtain ⟨v, hvS, hv⟩ := hS.meets (hcross i)
    exact ⟨(slot i v hv, ⟨v, hvS⟩), hv, rfl⟩
  choose f hf using hcode
  have hinj : Function.Injective f := by
    intro i j hij
    have hi := hf i
    rw [hij] at hi
    obtain ⟨hvi, hei⟩ := hi
    obtain ⟨hvj, hej⟩ := hf j
    exact hdistinct i j (f j).2.val hvi hvj (hei.trans hej.symm)
  have hle := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_prod, Nat.card_fin, Nat.card_coe_set_eq, hcard] at hle
  exact hle

/-- An equivalent convenient input is a uniform bound on the number of
indices whose crossing support contains a given vertex. -/
theorem card_le_of_multiplicity (U : ι → Set V)
    (hcross : ∀ i, Crosses G X Y (U i))
    (hmult : ∀ v : V, Nat.card {i : ι // v ∈ U i} ≤ Δ) :
    Nat.card ι ≤ Δ * maxDisjointPaths G X Y := by
  classical
  have hslots : ∀ v : V, ∃ f : {i : ι // v ∈ U i} → Fin Δ,
      Function.Injective f := by
    intro v
    let A := {i : ι // v ∈ U i}
    letI : Fintype A := Fintype.ofFinite A
    have hA : Fintype.card A ≤ Δ := by
      rw [← Nat.card_eq_fintype_card]
      exact hmult v
    let e := Fintype.equivFin A
    exact ⟨fun i => Fin.castLE hA (e i),
      (Fin.castLE_injective hA).comp e.injective⟩
  choose f hf using hslots
  refine card_le_of_slots U hcross (fun i v hi => f v ⟨i, hi⟩) ?_
  intro i j v hi hj he
  exact congrArg Subtype.val (hf v he)

/-- The single-graph walk formulation. Both endpoints of the crossing
may be interior vertices of the given walk. -/
theorem card_walks_le_of_slots {a b : ι → V}
    (w : ∀ i, G.Walk (a i) (b i))
    (hX : ∀ i, ∃ x ∈ (w i).support, x ∈ X)
    (hY : ∀ i, ∃ y ∈ (w i).support, y ∈ Y)
    (slot : ∀ (i : ι) (v : V), v ∈ (w i).support → Fin Δ)
    (hdistinct : ∀ (i j : ι) (v : V)
      (hi : v ∈ (w i).support) (hj : v ∈ (w j).support),
      slot i v hi = slot j v hj → i = j) :
    Nat.card ι ≤ Δ * maxDisjointPaths G X Y := by
  exact card_le_of_slots (fun i => {v | v ∈ (w i).support})
    (fun i => Crosses.of_visits (w i) (hX i) (hY i)) slot hdistinct

end Counting

/-! ## Charging outgoing neighbours in an ambient graph -/

variable {W : Type*} {H : SimpleGraph W}

/-- A visited vertex different from the final vertex has an outgoing
step along the walk. -/
theorem exists_outgoing_step {a b x : W} (w : H.Walk a b)
    (hx : x ∈ w.support) (hne : x ≠ b) :
    ∃ y : W, H.Adj x y ∧ UsesStep w.support x y := by
  revert hx hne
  induction w with
  | nil =>
    intro hx hne
    exact (hne (by simpa [Walk.support_nil] using hx)).elim
  | @cons a c b hac t ih =>
    intro hx hne
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with hx | hx
    · subst x
      refine ⟨c, hac, [], t.support.tail, ?_⟩
      cases t <;> rfl
    · obtain ⟨y, hy, l, r, he⟩ := ih hx hne
      refine ⟨y, hy, a :: l, r, ?_⟩
      rw [Walk.support_cons, he] <;> rfl

/-- The finite crossing graph has vertex map `e` into the ambient graph.
Each excursion contains a crossing in the finite graph and ends outside
its vertex set. Distinct excursions cannot use the same outgoing step
at a vertex of that graph. The degree bound is needed only there.

In particular an outgoing neighbour may lie outside the finite graph,
as can happen at the boundary of an annulus. -/
theorem card_le_of_outgoing_steps [Finite V]
    {ι : Type*} [Finite ι] {Δ : ℕ}
    (e : V → W) {a b : ι → W}
    (w : ∀ i, H.Walk (a i) (b i))
    (hcross : ∀ i, Crosses G X Y {v | e v ∈ (w i).support})
    (hend : ∀ i v, e v ≠ b i)
    (hdeg : ∀ v, (H.neighborSet (e v)).Finite ∧
      (H.neighborSet (e v)).ncard ≤ Δ)
    (hdistinct : ∀ (i j : ι) (v : V) (y : W),
      UsesStep (w i).support (e v) y →
      UsesStep (w j).support (e v) y → i = j) :
    Nat.card ι ≤ Δ * maxDisjointPaths G X Y := by
  classical
  refine card_le_of_multiplicity
    (fun i => {v | e v ∈ (w i).support}) hcross ?_
  intro v
  let I := {i : ι // e v ∈ (w i).support}
  have hout : ∀ i : I, ∃ y : ↥(H.neighborSet (e v)),
      UsesStep (w i.val).support (e v) y.val := by
    intro i
    obtain ⟨y, hy, hstep⟩ :=
      exists_outgoing_step (w i.val) i.property (hend i.val v)
    exact ⟨⟨y, hy⟩, hstep⟩
  choose y hy using hout
  have hinj : Function.Injective y := by
    intro i j hij
    have hi := hy i
    rw [hij] at hi
    exact Subtype.ext (hdistinct i.val j.val v (y j).val hi (hy j))
  letI : Fintype ↥(H.neighborSet (e v)) := (hdeg v).1.fintype
  have hle := Nat.card_le_card_of_injective y hinj
  exact hle.trans (by
    rw [Nat.card_coe_set_eq]
    exact (hdeg v).2)

/-! ## Combining the two colours -/

/-- The common bound for all extensions using these two crossing maxima. -/
def twoColorBound (Δ maxB maxW : ℕ) : ℕ :=
  Δ * (maxB + maxW)

theorem add_le_twoColorBound {Δ maxB maxW nB nW : ℕ}
    (hB : nB ≤ Δ * maxB) (hW : nW ≤ Δ * maxW) :
    nB + nW ≤ twoColorBound Δ maxB maxW := by
  unfold twoColorBound
  rw [Nat.mul_add]
  exact Nat.add_le_add hB hW

/-- Apply separate single-colour bounds to a partition of a finite
family of excursions. -/
theorem card_le_twoColorBound {ι : Type*}
    (s : Finset ι) (black : ι → Prop) [DecidablePred black]
    {Δ maxB maxW : ℕ}
    (hB : (s.filter black).card ≤ Δ * maxB)
    (hW : (s.filter (fun i => ¬ black i)).card ≤ Δ * maxW) :
    s.card ≤ twoColorBound Δ maxB maxW := by
  rw [← Finset.card_filter_add_card_filter_not (s := s) (p := black)]
  exact add_le_twoColorBound hB hW

/-! ## Uniform exponential tails -/

variable {Ω : Type*}

/-- The integer threshold uses a positive divisor even when `Δ = 0`. -/
theorem twoColorBound_tail_subset (Δ n : ℕ) (B W : Ω → ℕ) :
    {ω | n < twoColorBound Δ (B ω) (W ω)} ⊆
      {ω | n / (2 * Δ + 1) < B ω} ∪
      {ω | n / (2 * Δ + 1) < W ω} := by
  let d := 2 * Δ + 1
  intro ω hω
  change n < Δ * (B ω + W ω) at hω
  change n / d < B ω ∨ n / d < W ω
  by_cases hb : n / d < B ω
  · exact Or.inl hb
  right
  by_contra hw
  have hle : Δ * (B ω + W ω) ≤ n := by
    calc
      Δ * (B ω + W ω) ≤ Δ * (n / d + n / d) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (le_of_not_gt hb) (le_of_not_gt hw))
      _ = (2 * Δ) * (n / d) := by ring
      _ ≤ d * (n / d) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ n := by
        have h := Nat.div_add_mod n d
        omega
  exact (not_lt_of_ge hle) hω

variable [MeasurableSpace Ω] {ρ : Type*}

/-- The union bound holds for an arbitrary measure, without any
measurability or independence hypotheses on the two counts. -/
theorem twoColorBound_tail_le (μ : Measure Ω) (Δ n : ℕ) (B W : Ω → ℕ) :
    μ {ω | n < twoColorBound Δ (B ω) (W ω)} ≤
      μ {ω | n / (2 * Δ + 1) < B ω} +
      μ {ω | n / (2 * Δ + 1) < W ω} :=
  (measure_mono (twoColorBound_tail_subset Δ n B W)).trans
    (measure_union_le _ _)

/-- Uniformity includes every parameter `p`. Finiteness is recorded for
each tail event because `Measure.real` sends infinite mass to zero. -/
def UniformExpTail (μ : Measure Ω) (F : ρ → Ω → ℕ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (p : ρ) (n : ℕ),
    μ {ω | n < F p ω} ≠ ⊤ ∧
    μ.real {ω | n < F p ω} ≤ C * Real.exp (-c * (n : ℝ))

/-- For a finite measure only the real-valued estimates need to be given. -/
theorem uniformExpTail_iff_real (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : ρ → Ω → ℕ) :
    UniformExpTail μ F ↔
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (p : ρ) (n : ℕ),
        μ.real {ω | n < F p ω} ≤ C * Real.exp (-c * (n : ℝ)) := by
  constructor
  · rintro ⟨C, c, hC, hc, h⟩
    exact ⟨C, c, hC, hc, fun p n => (h p n).2⟩
  · rintro ⟨C, c, hC, hc, h⟩
    exact ⟨C, c, hC, hc, fun p n => ⟨measure_ne_top _ _, h p n⟩⟩

/-- Rounding down the threshold costs a factor `exp r` and divides
the exponential rate by `d`. -/
private theorem exp_div_le {C c r : ℝ} (hC : 0 < C)
    (hr : 0 < r) (hrc : r ≤ c) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    C * Real.exp (-c * ((n / d : ℕ) : ℝ)) ≤
      C * Real.exp r * Real.exp (-(r / (d : ℝ)) * (n : ℝ)) := by
  have hn : n ≤ (n / d + 1) * d := by
    calc
      n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
      _ ≤ d * (n / d) + d := Nat.add_le_add le_rfl (Nat.mod_lt n hd).le
      _ = (n / d + 1) * d := by ring
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdiv : (n : ℝ) / (d : ℝ) ≤ ((n / d : ℕ) : ℝ) + 1 := by
    apply (div_le_iff₀ hd').mpr
    exact_mod_cast hn
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply Real.exp_le_exp.mpr
  calc
    -c * ((n / d : ℕ) : ℝ) ≤ -r * ((n / d : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (neg_le_neg hrc) (by positivity)
    _ = r - r * (((n / d : ℕ) : ℝ) + 1) := by ring
    _ ≤ r - r * ((n : ℝ) / (d : ℝ)) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hdiv hr.le) _
    _ = r + -(r / (d : ℝ)) * (n : ℝ) := by ring

/-- Uniform exponential tails of the two maxima give a uniform
exponential tail for the excursion bound. The input constants may
differ between the two colours. -/
theorem uniformExpTail_twoColorBound {μ : Measure Ω}
    (Δ : ℕ) {B W : ρ → Ω → ℕ}
    (hB : UniformExpTail μ B) (hW : UniformExpTail μ W) :
    UniformExpTail μ (fun p ω => twoColorBound Δ (B p ω) (W p ω)) := by
  obtain ⟨CB, cB, hCB, hcB, hB⟩ := hB
  obtain ⟨CW, cW, hCW, hcW, hW⟩ := hW
  let r := min cB cW
  let d := 2 * Δ + 1
  have hr : 0 < r := lt_min hcB hcW
  have hd : 0 < d := Nat.succ_pos _
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  refine ⟨CB * Real.exp r + CW * Real.exp r, r / (d : ℝ),
    add_pos (mul_pos hCB (Real.exp_pos _)) (mul_pos hCW (Real.exp_pos _)),
    div_pos hr hd', ?_⟩
  intro p n
  obtain ⟨hfB, hb⟩ := hB p (n / d)
  obtain ⟨hfW, hw⟩ := hW p (n / d)
  have hu : μ {ω | n < twoColorBound Δ (B p ω) (W p ω)} ≤
      μ {ω | n / d < B p ω} + μ {ω | n / d < W p ω} :=
    twoColorBound_tail_le μ Δ n (B p) (W p)
  have hfin : μ {ω | n / d < B p ω} + μ {ω | n / d < W p ω} ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hfB, hfW⟩
  refine ⟨ne_top_of_le_ne_top hfin hu, ?_⟩
  have hreal :
      μ.real {ω | n < twoColorBound Δ (B p ω) (W p ω)} ≤
        μ.real {ω | n / d < B p ω} + μ.real {ω | n / d < W p ω} := by
    have h := ENNReal.toReal_mono hfin hu
    rw [ENNReal.toReal_add hfB hfW] at h
    exact h
  refine hreal.trans ?_
  rw [add_mul]
  exact add_le_add
    (hb.trans (exp_div_le hCB hr (min_le_left cB cW) hd n))
    (hw.trans (exp_div_le hCW hr (min_le_right cB cW) hd n))

/-- Real-valued formulation for any finite measure. The constants in
the conclusion are chosen before the parameters and thresholds. -/
theorem twoColorBound_expTail_real (μ : Measure Ω) [IsFiniteMeasure μ]
    (Δ : ℕ) (B W : ρ → Ω → ℕ)
    (hB : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (p : ρ) (n : ℕ),
      μ.real {ω | n < B p ω} ≤ C * Real.exp (-c * (n : ℝ)))
    (hW : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (p : ρ) (n : ℕ),
      μ.real {ω | n < W p ω} ≤ C * Real.exp (-c * (n : ℝ))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (p : ρ) (n : ℕ),
      μ.real {ω | n < twoColorBound Δ (B p ω) (W p ω)} ≤
        C * Real.exp (-c * (n : ℝ)) := by
  exact (uniformExpTail_iff_real μ
    (fun p ω => twoColorBound Δ (B p ω) (W p ω))).mp
      (uniformExpTail_twoColorBound Δ
        ((uniformExpTail_iff_real μ B).mpr hB)
        ((uniformExpTail_iff_real μ W).mpr hW))

end Count
end
end FixedChart
