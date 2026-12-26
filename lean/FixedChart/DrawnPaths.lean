-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0.
module
public import FixedChart.Clip

@[expose] public section

/-! # Proper crossings of the finite drawn graph
Version 1. -/

open Filter MeasureTheory BulkTransport PercolationRSW CriticalCharts
open scoped Topology ComplexConjugate Classical

namespace FixedChart
noncomputable section

namespace Collar
variable {T : PeriodicTriangulation} {n : ℂ} {r s : ℝ}

def Strip.route (w : Strip T n r s) (hw : w.path.IsPath) : Route T n r s where
  lo := ⟨w.port false,w.inside _ w.path.start_mem_support,w.enter⟩
  hi := ⟨w.port true,w.inside _ w.path.end_mem_support,w.leave⟩
  source := rfl
  target := rfl
  path := w.path
  simple := hw
  vertices := w.inside
  edges := w.safe

theorem foot_open (f : Cuts T n r s) (e : EndPoint T n r s) :
    foot e f ∈ openSeg (T.pos e.val.2.1) (T.pos e.val.2.2) :=
  ⟨(f e).t, (f e).start,(f e).stop, rfl⟩

def Route.strip (D : Drawing T n r s) (w : Route T n r s) : Strip T n r s where
  a := w.lo.val.2.1
  b := w.hi.val.2.1
  path := w.path
  left := w.lo.val.2.2
  right := w.hi.val.2.2
  inside := w.vertices
  safe := w.edges
  enter := ⟨w.lo.property.2.1,w.lo.property.2.2.1,by
    simpa only [w.source, Bool.false_eq_true, ↓reduceIte] using w.lo.property.2.2.2⟩
  leave := ⟨w.hi.property.2.1,w.hi.property.2.2.1,by
    simpa only [w.target, ↓reduceIte] using w.hi.property.2.2.2⟩
  contact := foot w.hi D.f
  contact_mem := foot_open _ _
  contact_norm := by simpa only [foot,w.target, ↓reduceIte] using (D.f w.hi).radius

theorem paths_eq (D : Drawing T n r s) (word : Fin 3 → Bool) :
    simpleCut T n r s word = drawn D word := by
  ext a
  constructor
  · rintro ⟨w,hp,hd,ho,hv,hc⟩
    refine ⟨fun i => (w i).route (hp i), hd, ?_, hv,fun i => ⟨hc i false,hc i true⟩⟩
    have eq (i) : foot ((w i).route (hp i)).hi D.f = (w i).contact :=
      (D.order _ rfl _ (w i).contact_mem (w i).contact_norm).symm
    simp only [eq]
    exact ho
  · rintro ⟨w,hd,ho,hv,hc⟩
    refine ⟨fun i => (w i).strip D,fun i => (w i).simple,hd,ho,hv,?_⟩
    intro i b
    cases b
    · have he : ((w i).strip D).port false = (w i).lo.val := by
        change (false,(w i).lo.val.2) = _
        rw [← (w i).source]
      rw [he]
      exact (hc i).1
    · have he : ((w i).strip D).port true = (w i).hi.val := by
        change (true,(w i).hi.val.2) = _
        rw [← (w i).target]
      rw [he]
      exact (hc i).2

end Collar

end
end FixedChart
