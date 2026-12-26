-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Clip
public import PercolationRSW.PlanarGeometry

@[expose] public section

/-! # First hits of the clipping circles
Version 1. -/

set_option autoImplicit false

open PercolationRSW

namespace FixedChart
noncomputable section
namespace Collar

/-- A continuous function starting strictly below a level and ending
strictly above it has a first hit in the open parameter interval. -/
private theorem stop_first_level (f : ℝ → ℝ) (c : ℝ) {a : ℝ}
    (hf : Continuous f) (ha : 0 ≤ a) (h0 : f 0 < c) (hend : c < f a) :
    ∃ t ∈ Set.Ioo (0 : ℝ) a, f t = c ∧
      ∀ u ∈ Set.Ico (0 : ℝ) t, f u < c := by
  let K : Set ℝ := Set.Icc 0 a ∩ {u | c ≤ f u}
  have hclosed : IsClosed {u | c ≤ f u} :=
    isClosed_le continuous_const hf
  have hK : IsCompact K :=
    isCompact_Icc.inter_right hclosed
  have hne : K.Nonempty := ⟨a, ⟨ha, le_rfl⟩, hend.le⟩
  obtain ⟨t, ht⟩ := hK.exists_isLeast hne
  have htI : t ∈ Set.Icc (0 : ℝ) a := ht.1.1
  have hct : c ≤ f t := ht.1.2
  have hmid : c ∈ f '' Set.Icc 0 t :=
    intermediate_value_Icc htI.1 hf.continuousOn ⟨h0.le, hct⟩
  obtain ⟨v, hv, he⟩ := hmid
  have hvK : v ∈ K :=
    ⟨⟨hv.1, hv.2.trans htI.2⟩, he.symm.le⟩
  have heq : f t = c :=
    (congrArg f (le_antisymm (ht.2 hvK) hv.2)).trans he
  refine ⟨t, ⟨lt_of_le_of_ne htI.1 ?_, lt_of_le_of_ne htI.2 ?_⟩,
    heq, ?_⟩
  · intro e
    exact h0.ne ((congrArg f e).trans heq)
  · intro e
    exact hend.ne (heq.symm.trans (congrArg f e))
  · intro u hu
    by_contra! hcu
    have huK : u ∈ K :=
      ⟨⟨hu.1, hu.2.le.trans htI.2⟩, hcu⟩
    exact hu.2.not_ge (ht.2 huK)

/-- Along a chord of length at most `d`, the radius differs from
the starting radius by at most `d`. -/
private theorem stop_radial_bounds {x y : ℂ} {d : ℝ}
    (hxy : ‖x - y‖ ≤ d) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ‖x‖ - d ≤ ‖line x y u‖ ∧ ‖line x y u‖ ≤ ‖x‖ + d := by
  have hd : ‖x - line x y u‖ ≤ d := by
    have he : x - line x y u = (u : ℂ) * (x - y) := by
      rw [line, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans hxy
  constructor
  · linarith only [hd, norm_le_norm_sub_add x (line x y u)]
  · rw [norm_sub_rev] at hd
    linarith only [hd, norm_le_norm_sub_add (line x y u) x]

/-- Every valid port admits a first hit of its designated circle.
A strict inner dip suffices even when the chord returns outside
the inner circle before reaching its other vertex. -/
theorem cuts_exist (T : PeriodicTriangulation) (n : ℂ) {r s : ℝ}
    (hr : 0 < r) (hgap : r + 4*T.dMax < s) :
    Nonempty (Cuts T n r s) := by
  have hsep : r + 2*T.dMax < s := by
    linarith only [hgap, T.dMax_nonneg]
  refine ⟨fun e : EndPoint T n r s => Classical.choice ?_⟩
  rcases e with ⟨⟨b, x, y⟩, he⟩
  change Nonempty (Stop (T.pos x) (T.pos y) r s b)
  dsimp only [validPort, retained] at he
  obtain ⟨hx, hxy, _, hb⟩ := he
  let F (u : ℝ) : ℝ := ‖line (T.pos x) (T.pos y) u‖
  have hF : Continuous F := by
    unfold F line
    fun_prop
  have h0 : r < F 0 ∧ F 0 < s := by
    simpa only [F, line_zero] using hx.2
  have hbound (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      ‖T.pos x‖ - T.dMax ≤ F u ∧ F u ≤ ‖T.pos x‖ + T.dMax :=
    stop_radial_bounds (T.edge_dist_le_dMax hxy) u hu
  cases b with
  | false =>
    -- A point strictly inside the inner circle bounds the search interval.
    change dips T r x y at hb
    obtain ⟨z, ⟨a, ha0, ha1, rfl⟩, hz⟩ := hb
    change F a < r at hz
    have hnear : ‖T.pos x‖ < r + T.dMax := by
      linarith only [hz, (hbound a ⟨ha0, ha1⟩).1]
    have hstay (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : F u < s := by
      linarith only [hnear, hsep, (hbound u hu).2]
    obtain ⟨t, ht, heq, hbefore⟩ :=
      stop_first_level (fun u => -F u) (-r) hF.neg ha0
        (neg_lt_neg h0.1) (neg_lt_neg hz)
    have ht1 : t < 1 := ht.2.trans_le ha1
    refine ⟨⟨t, ht.1, ht1, ?_, ?_⟩⟩
    · change F t = r
      simpa using heq
    · intro u hu
      refine ⟨?_, hstay u ⟨hu.1, hu.2.le.trans ht1.le⟩⟩
      change r < F u
      simpa using hbefore u hu
  | true =>
    -- The exterior neighbor keeps the entire chord above the inner radius.
    change s < ‖T.pos y‖ at hb
    have h1 : s < F 1 := by
      simpa only [F, line_one] using hb
    have hnear : s < ‖T.pos x‖ + T.dMax :=
      h1.trans_le (hbound 1 ⟨zero_le_one, le_rfl⟩).2
    have hstay (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : r < F u := by
      linarith only [hnear, hsep, (hbound u hu).1]
    obtain ⟨t, ht, heq, hbefore⟩ :=
      stop_first_level F s hF zero_le_one h0.2 h1
    refine ⟨⟨t, ht.1, ht.2, heq, ?_⟩⟩
    intro u hu
    exact ⟨hstay u ⟨hu.1, hu.2.le.trans ht.2.le⟩, hbefore u hu⟩

end Collar

end
end FixedChart
