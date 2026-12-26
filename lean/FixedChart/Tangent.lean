-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Period
public import FixedChart.Discard
public import FixedChart.Trim
public import FixedChart.Match

@[expose] public section

/-! # Arbitrary colors and centers in the half-plane estimate
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Collar
variable {T : PeriodicTriangulation}

theorem cut_triple (n : ℂ) {r s a b : ℝ} (hr : 0 < r) (ha : r < a)
    (hb : b < s) (hab : a + 4*T.dMax < b) (hi : regular T a) (ho : regular T b) :
    MatchedBy (half T 0 n r s) (cutEvent T n a b) := by
  apply match_cuts
  rintro ω ⟨S,hS,h⟩
  have hx (i) : ∃ (u : Strip T n a b) (c : Bool),
      ∀ z ∈ u.path.support, z ∈ S i ∧ ω z = c := by
    obtain ⟨v,w,q,c,hv,hw,hq⟩ := h i
    have hp (z) (hz : z ∈ q.support) : positive T n z := by
      simpa only [Set.mem_ofPred_eq, sub_zero, positive] using (hq z hz).2.1
    rw [sub_zero] at hv hw
    obtain ⟨u,hu⟩ := trim (hr.trans ha) hab hi ho q hp (hv.trans ha) (hb.trans_le hw)
    exact ⟨u,c,fun z hz => ⟨(hq z (hu z hz)).1,(hq z (hu z hz)).2.2⟩⟩
  choose u c hu using hx
  exact ⟨u,c,fun i j hij => Set.disjoint_left.mpr fun z hi hj =>
    Set.disjoint_left.mp (hS hij) (hu i z hi).1 (hu j z hj).1,fun i z hz => (hu i z hz).2⟩

theorem tangent_bound (eq : OrderedColors T) (alt : AlternatingBound T) : TangentBound T := by
  have := FixedChart.prob T
  obtain ⟨C,L,hC,hL,h⟩ := alt
  let A := max 4096 (512*(18^2)*C)
  have hA : 0 < A := lt_of_lt_of_le (by norm_num : (0:ℝ) < 4096) (le_max_left _ _)
  refine ⟨A,max L (max (10*T.dLambda) (10*T.dMax)),hA,hL.trans_le (le_max_left _ _),?_⟩
  intro x y r s hlarge hrs
  rw [max_le_iff,max_le_iff] at hlarge
  obtain ⟨hl,hΛ,hd⟩ := hlarge
  have hr : 0 < r := hL.trans_le hl
  have hs : 0 < s := by linarith
  by_cases hshort : s ≤ 64*r
  · have hb : (1/64:ℝ) ≤ r/s := by rw [le_div_iff₀ hs]; linarith
    calc
      _ ≤ T.critMeasure.real Set.univ := measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
      _ = 4096*(1/64:ℝ)^2 := by rw [probReal_univ]; norm_num
      _ ≤ A*(r/s)^2 := mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by norm_num) hb 2)
        (sq_nonneg _) hA.le
  obtain ⟨d,n,hn,hsub⟩ := disk_to_half T x y hΛ hrs
  obtain ⟨a,⟨ha,ha'⟩,hia⟩ := regular_between T (show 2*r < 3*r by linarith)
  obtain ⟨b,⟨hb,hb'⟩,hob⟩ := regular_between T (show s/3 < s/2 by linarith)
  have hgap : a + 4*T.dMax < b := by linarith
  have hc := cut_triple n (by positivity) ha hb' hgap hia hob
  have hp := color_reduction T.critMeasure hc (eq n hn a b (by linarith) hgap hia hob)
    ((alternate_prob T n a b (by linarith)).trans (h n hn (2*a) b (by linarith) (by linarith)))
  have hratio : 2*a/b ≤ 18*(r/s) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith : 0 < b) hs]
    nlinarith [mul_lt_mul_of_pos_right ha' hs, mul_lt_mul_of_pos_left hb hr]
  calc
    _ ≤ T.critMeasure.real (half T ((d.1:ℂ)*T.v₁ + (d.2:ℂ)*T.v₂) n (2*r) (s/2)) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ T.critMeasure.real (half T 0 n (2*r) (s/2)) := period_half T d n _ _
    _ ≤ 512 * (C*(2*a/b)^2) := hp
    _ ≤ 512 * (C*(18*(r/s))^2) := by
      have hapos : 0 < a := by linarith
      have hbpos : 0 < b := by linarith
      gcongr
    _ = (512 * 18^2 * C) * (r/s)^2 := by ring
    _ ≤ A * (r/s)^2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end Collar

end
end FixedChart
