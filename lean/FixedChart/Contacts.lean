-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module

public import Mathlib
public import FixedChart.Defs
public import FixedChart.Rectangle

@[expose] public section

/-! # Uniqueness and strict order of outer contacts
Version 1. -/

set_option autoImplicit false

open PercolationRSW SimpleGraph
open scoped ComplexConjugate

namespace FixedChart
noncomputable section
namespace Collar

/-! ## Coordinates on the open semicircle -/

private theorem inner_eq_re_conj_mul (n z : ℂ) :
    inner ℝ n z = (conj n * z).re := by
  have h : inner ℝ (n + z) (n + z) = ‖n + z‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq]
  have hc : inner ℝ z n = inner ℝ n z := by
    rw [real_inner_comm]
  rw [inner_add_left, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hc] at h
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h ⊢
  linear_combination h / 2

private theorem abscissa_eq_im (n z : ℂ) :
    abscissa n z = (conj n * z).im := by
  simp only [abscissa, inner_eq_re_conj_mul, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
  ring

/-- On the right half-plane the norm and imaginary part determine a point. -/
private theorem eq_of_norm_im {x y : ℂ}
    (hx : 0 < x.re) (hy : 0 < y.re)
    (he : ‖x‖ = ‖y‖) (hi : x.im = y.im) : x = y := by
  have hs : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by rw [he]
  simp only [Complex.sq_norm, Complex.normSq_apply, hi] at hs
  refine Complex.ext ?_ hi
  apply mul_left_cancel₀ (add_pos hx hy).ne'
  linear_combination hs

/-- A nonzero normal suffices for injectivity of the boundary coordinate
on the open semicircle. -/
theorem abscissa_injOn_of_ne_zero {n : ℂ} (hn : n ≠ 0) (s : ℝ) :
    Set.InjOn (abscissa n) {z : ℂ | ‖z‖ = s ∧ 0 < inner ℝ n z} := by
  rintro z ⟨hz, hp⟩ z' ⟨hz', hp'⟩ he
  have hc : conj n ≠ 0 := by
    apply norm_pos_iff.mp
    rw [Complex.norm_conj]
    exact norm_pos_iff.mpr hn
  rw [inner_eq_re_conj_mul] at hp hp'
  rw [abscissa_eq_im, abscissa_eq_im] at he
  apply mul_left_cancel₀ hc
  refine eq_of_norm_im hp hp' ?_ he
  rw [norm_mul, norm_mul, hz, hz']

/-- The abscissa is injective on the open semicircle with unit inward
normal `n` and radius `s`. -/
theorem abscissa_injOn {n : ℂ} (hn : ‖n‖ = 1) (s : ℝ) :
    Set.InjOn (abscissa n) {z : ℂ | ‖z‖ = s ∧ 0 < inner ℝ n z} := by
  apply abscissa_injOn_of_ne_zero
  apply norm_pos_iff.mp
  rw [hn]
  exact zero_lt_one

/-- An open segment with both endpoints in the positive half-plane
lies in that half-plane. -/
private theorem inner_pos_openSeg {n x y z : ℂ} (hz : z ∈ openSeg x y)
    (hx : 0 < inner ℝ n x) (hy : 0 < inner ℝ n y) :
    0 < inner ℝ n z := by
  obtain ⟨t, ht, ht', he⟩ := hz
  have hmul (a : ℝ) (w : ℂ) :
      inner ℝ n ((a : ℂ) * w) = a * inner ℝ n w := by
    rw [inner_eq_re_conj_mul, inner_eq_re_conj_mul, mul_left_comm,
      Complex.re_ofReal_mul]
  rw [he, inner_add_right, hmul, hmul]
  exact add_pos (mul_pos (sub_pos.mpr ht') hx) (mul_pos ht hy)

/-! ## Contacts on straight edges -/

/-- An edge starting strictly inside the circle has at most one contact
with the circle in its open segment. -/
theorem contact_unique {x y z z' : ℂ} {s : ℝ}
    (hx : ‖x‖ < s)
    (hz : z ∈ openSeg x y) (hz' : z' ∈ openSeg x y)
    (hs : ‖z‖ = s) (hs' : ‖z'‖ = s) : z = z' := by
  let f (t : ℝ) : ℂ := ((1 - t : ℝ) : ℂ) * x + (t : ℂ) * y
  have hle (a b : ℝ) (ha : 0 < a)
      (hfa : ‖f a‖ = s) (hfb : ‖f b‖ = s) : b ≤ a := by
    apply le_of_not_gt
    intro hab
    have he : ((b - a : ℝ) : ℂ) * x + (a : ℂ) * f b =
        (b : ℂ) * f a := by
      unfold f
      push_cast
      ring
    have ht := norm_add_le (((b - a : ℝ) : ℂ) * x) ((a : ℂ) * f b)
    rw [he] at ht
    simp only [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (ha.trans hab).le,
      Real.norm_of_nonneg (sub_nonneg.mpr hab.le),
      Real.norm_of_nonneg ha.le, hfa, hfb] at ht
    have hlt := mul_lt_mul_of_pos_left hx (sub_pos.mpr hab)
    rw [sub_mul b a s, lt_sub_iff_add_lt] at hlt
    exact hlt.not_ge ht
  obtain ⟨a, ha, _, rfl⟩ := hz
  obtain ⟨b, hb, _, rfl⟩ := hz'
  exact congrArg f (le_antisymm (hle b a hb hs' hs) (hle a b ha hs hs'))

variable {T : PeriodicTriangulation} {n : ℂ} {r s : ℝ}

/-- Two outward edges with distinct retained vertices have distinct
contact abscissae. Their exterior neighbors may coincide. -/
theorem contact_abscissa_ne {u v u' v' : T.V} {z z' : ℂ}
    (hne : u ≠ u')
    (hu : positive T n u ∧ ‖T.pos u‖ < s)
    (hu' : positive T n u' ∧ ‖T.pos u'‖ < s)
    (hv : T.G.Adj u v ∧ positive T n v ∧ s < ‖T.pos v‖)
    (hv' : T.G.Adj u' v' ∧ positive T n v' ∧ s < ‖T.pos v'‖)
    (hz : z ∈ openSeg (T.pos u) (T.pos v))
    (hz' : z' ∈ openSeg (T.pos u') (T.pos v'))
    (hs : ‖z‖ = s) (hs' : ‖z'‖ = s) :
    abscissa n z ≠ abscissa n z' := by
  have hedges : s(u, v) ≠ s(u', v') := by
    intro he
    rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · exact hne rfl
    · exact (hu.2.trans hv.2.2).not_ge (hu'.2.trans hv'.2.2).le
  have hp := inner_pos_openSeg (n := n) hz hu.1 hv.2.1
  have hp' := inner_pos_openSeg (n := n) hz' hu'.1 hv'.2.1
  have hn : n ≠ 0 := by
    intro h
    rw [inner_eq_re_conj_mul, h, map_zero, zero_mul, Complex.zero_re] at hp
    exact lt_irrefl _ hp
  intro he
  have heq : z = z' :=
    abscissa_injOn_of_ne_zero hn s ⟨hs, hp⟩ ⟨hs', hp'⟩ he
  subst z'
  exact Set.disjoint_left.mp (T.edges_planar hv.1 hv'.1 hedges) hz hz'

/-! ## Strict order for strips and arms -/

/-- Disjoint walk supports force distinct terminal vertices. -/
private theorem ends_ne {V : Type} {G : SimpleGraph V} {a b c d : V}
    (p : G.Walk a b) (q : G.Walk c d)
    (hd : Disjoint {v | v ∈ p.support} {v | v ∈ q.support}) : b ≠ d := by
  intro he
  subst d
  exact Set.disjoint_left.mp hd (Walk.end_mem_support p) (Walk.end_mem_support q)

/-- The weak contact order of three separate strips is strict. -/
theorem strip_strict (w : Fin 3 → Strip T n r s)
    (hsep : separate w) (hord : ordered w) :
    StrictMono (fun i => abscissa n (w i).contact) := by
  intro i j hij
  have hi := (w i).inside _ (Walk.end_mem_support (w i).path)
  have hj := (w j).inside _ (Walk.end_mem_support (w j).path)
  have hb := ends_ne (w i).path (w j).path (hsep hij.ne)
  refine lt_of_le_of_ne (hord hij.le) ?_
  exact contact_abscissa_ne (T := T) (n := n) (s := s)
    hb ⟨hi.1, hi.2.2⟩ ⟨hj.1, hj.2.2⟩
    (w i).leave (w j).leave
    (w i).contact_mem (w j).contact_mem
    (w i).contact_norm (w j).contact_norm

/-- The weak contact order in the alternating arm event is strict. -/
theorem arm_strict (w : Fin 3 → Arm T n r s)
    (hsep : Pairwise (fun i j =>
      Disjoint {v | v ∈ (w i).path.support} {v | v ∈ (w j).path.support}))
    (hord : Monotone (fun i => abscissa n (w i).contact)) :
    StrictMono (fun i => abscissa n (w i).contact) := by
  intro i j hij
  have hi := (w i).inside _ (Walk.end_mem_support (w i).path)
  have hj := (w j).inside _ (Walk.end_mem_support (w j).path)
  have hb := ends_ne (w i).path (w j).path (hsep hij.ne)
  refine lt_of_le_of_ne (hord hij.le) ?_
  exact contact_abscissa_ne (T := T) (n := n) (s := s)
    hb ⟨hi.1, hi.2.1⟩ ⟨hj.1, hj.2.1⟩
    (w i).leave (w j).leave
    (w i).contact_mem (w j).contact_mem
    (w i).contact_norm (w j).contact_norm

end Collar

end
end FixedChart
