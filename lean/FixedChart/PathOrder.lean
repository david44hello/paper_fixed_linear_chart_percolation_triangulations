-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Contacts
public import FixedChart.SimpleArms
public import FixedChart.OrderedPaths

@[expose] public section

/-! # Geometric order after erasing loops from all three paths
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Collar
variable {T : PeriodicTriangulation} {n : ℂ} {r s : ℝ}

theorem arm_equiv : alternating T n r s = simpleAlternating T n r s := by
  ext ω
  constructor
  · rintro ⟨w,hd,ho,hc⟩
    choose q hp hs he using fun i => simple_arm (w i)
    refine ⟨q,hp,?_,?_,fun i v h => hc i v (hs i h)⟩
    · intro i j hij
      exact Set.disjoint_left.mpr fun _ hu hv => Set.disjoint_left.mp (hd hij) (hs i hu) (hs j hv)
    · simp only [he]
      exact arm_strict w hd ho
  · rintro ⟨w,_,hd,ho,hc⟩
    exact ⟨w,hd,ho.monotone,hc⟩

theorem cut_equiv (w : Fin 3 → Bool) : finiteCut T n r s w = simpleCut T n r s w := by
  ext a
  constructor
  · rintro ⟨p,hd,ho,hv,hc⟩
    choose q hp hs he hport using fun i => simple_strip (p i)
    refine ⟨q,hp,?_,?_,fun i v h => hv i v (hs i h),?_⟩
    · intro i j hij
      exact Set.disjoint_left.mpr fun _ hu hv => Set.disjoint_left.mp (hd hij) (hs i hu) (hs j hv)
    · simp only [he]
      exact strip_strict p hd ho
    · intro i b
      rw [hport]
      exact hc i b
  · rintro ⟨q,_,hd,ho,hv,hc⟩
    exact ⟨q,hd,ho.monotone,hv,hc⟩

theorem alternating_of_simple (h : AlternatingSimpleBound T) : AlternatingBound T := by
  simpa only [AlternatingSimpleBound,AlternatingBound,arm_equiv] using h

theorem ordered_of_finite (hc : VertexCovered T) (h : FiniteOrdered T) : OrderedColors T := by
  intro n hn r s hr hs hi ho w
  rw [cut_marginal hc,cut_marginal hc,cut_equiv,cut_equiv]
  exact h n hn r s hr hs hi ho w

end Collar

end
end FixedChart
