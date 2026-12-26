module
public import BulkTransport.Defs
import all PercolationRSW.FiniteOrthogonality

@[expose] public section

/-! # Finite support and integrability from the companion
Copyright (C) Dave Goel 2026--now. Licensed under Apache-2.0.
Version 1. Extracted from Tags, Partition, Dual, LabelSupport and PlaneEnergy
in the second companion. Omitted gate and partition
results and shortened the import chain. -/

namespace BulkTransport

open PercolationRSW
open scoped Classical Sym2

variable {T : PeriodicTriangulation} {ω : T.V → Bool} {l : T.Label} {t : T.F}

theorem off_component (ht : ¬ T.vertexOnDualSet l.1 t)
    (hl : T.IsActiveLabel ω l) {k : Fin 3} (hk : (t,k) ∈ l.2) (j : Fin 3) :
    (t,j) ∈ l.2 := by
  obtain ⟨d,hd,he⟩ := hl.2.2
  rw [he] at hk ⊢
  have hj : T.dualEdgeOfSpoke (t,j) ∉ l.1 := fun h => ht ⟨j,h⟩
  refine ⟨hd,hj,Or.inr ?_⟩
  rcases hk.2.2 with heq | ⟨u,v,hu,hv,hd',hv',hp⟩
  · have he' : t = d.1 ∨ t = (T.oppSpoke d).1 := by
      rcases Sym2.eq_iff.mp heq with h | h
      · exact Or.inl h.1.symm
      · exact Or.inr h.2.symm
    exact ⟨t,t,ht,ht,he',Or.inl rfl,.refl _⟩
  · refine ⟨u,t,hu,ht,hd',Or.inl rfl,hp.trans ?_⟩
    rcases hv' with he' | he'
    · subst v; exact .refl _
    · have hadj : T.dualGraph.Adj t v := ⟨k,he'.symm⟩
      have hlink : (T.dualGraph.induce {w | ¬ T.vertexOnDualSet l.1 w}).Adj
          ⟨v,hv⟩ ⟨t,ht⟩ := hadj.symm
      exact hlink.reachable

theorem Z_off (ht : ¬ T.vertexOnDualSet l.1 t) (hl : T.IsActiveLabel ω l) :
    T.Zval ω l t = 0 := by
  unfold PeriodicTriangulation.Zval
  by_cases h : ∃ k, (t,k) ∈ l.2
  · obtain ⟨k,hk⟩ := h
    have hall (j : Fin 3) : T.IsActiveLabel ω l ∧ T.dualEdgeOfSpoke (t,j) ∉ l.1 ∧
        (t,j) ∈ l.2 := ⟨hl,fun hm => ht ⟨j,hm⟩,off_component ht hl hk j⟩
    have heq (j : Fin 3) : (if T.IsActiveLabel ω l ∧ T.dualEdgeOfSpoke (t,j) ∉ l.1 ∧
        (t,j) ∈ l.2 then (1 : ℂ) else 0) = 1 := ite_eq_left (hall j)
    simp only [heq,mul_one,Fin.sum_univ_three]
    simpa using omega3_sum_zero
  · push Not at h
    simp [h]


end BulkTransport

namespace BulkTransport

open PercolationRSW Finset
open scoped Classical ComplexConjugate

noncomputable section

variable {T : PeriodicTriangulation} {ω : T.V → Bool} {l : T.Label}

def faces (T : PeriodicTriangulation) (l : T.Label) : Finset T.F :=
  (l.1.biUnion Sym2.toFinset).filter (fun t => t ∈ T.taggedFaces l)

theorem faces_iff {t : T.F} : t ∈ faces T l ↔ t ∈ T.taggedFaces l := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨j,hj⟩ := h.1
  exact mem_biUnion.mpr ⟨_,hj,Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩

theorem zero_untagged (hl : T.IsActiveLabel ω l) {t : T.F} (ht : t ∉ faces T l) :
    T.Zval ω l t = 0 := by
  by_cases h : T.vertexOnDualSet l.1 t
  · unfold PeriodicTriangulation.Zval
    refine sum_eq_zero fun j _ => ?_
    have hn : ¬ (T.IsActiveLabel ω l ∧ T.dualEdgeOfSpoke (t,j) ∉ l.1 ∧ (t,j) ∈ l.2) :=
      fun h' => ht (faces_iff.mpr ⟨h,j,h'.2⟩)
    rw [ite_eq_right hn,mul_zero]
  · exact Z_off h hl


end
end BulkTransport

namespace BulkTransport.Dual

open PercolationRSW Finset
open scoped Sym2 Classical

variable {T : PeriodicTriangulation} {ω : T.V → Bool}
  {t u : T.F} {d : T.F × Fin 3} {l k : T.Label}

theorem opposite (T : PeriodicTriangulation) (d : T.F × Fin 3) :
    T.triVerts (T.oppSpoke d).1 ((T.oppSpoke d).2 + 1) = T.triVerts d.1 (d.2 + 2) ∧
    T.triVerts (T.oppSpoke d).1 ((T.oppSpoke d).2 + 2) = T.triVerts d.1 (d.2 + 1) :=
  (Classical.choose_spec (T.edge_two_faces (T.tri_adj d.1 (d.2 + 2) (d.2 + 1)
    (PeriodicTriangulation.fin3_add2_ne_add1 d.2)))).1

theorem opposite_twice (T : PeriodicTriangulation) (d : T.F × Fin 3) :
    T.oppSpoke (T.oppSpoke d) = d :=
  ((Classical.choose_spec (T.edge_two_faces (T.tri_adj (T.oppSpoke d).1
    ((T.oppSpoke d).2 + 2) ((T.oppSpoke d).2 + 1)
    (PeriodicTriangulation.fin3_add2_ne_add1 _)))).2 d
    ⟨(opposite T d).2.symm,(opposite T d).1.symm⟩).symm

theorem edge_flip (T : PeriodicTriangulation) (d : T.F × Fin 3) :
    T.dualEdgeOfSpoke (T.oppSpoke d) = T.dualEdgeOfSpoke d := by
  unfold PeriodicTriangulation.dualEdgeOfSpoke
  rw [opposite_twice,Sym2.eq_swap]

private theorem triangle_inj (T : PeriodicTriangulation) (t : T.F) :
    Function.Injective (T.triVerts t) :=
  fun i j he => by_contra fun hn => (T.tri_adj t i j hn).ne he

private theorem bary_mem (T : PeriodicTriangulation) (t : T.F) :
    (∑ v ∈ univ.image (T.triVerts t), T.pos v) / 3 ∈ openTriangle (T.triPos t) := by
  rw [sum_image (triangle_inj _ _).injOn,Fin.sum_univ_three]
  refine ⟨1/3,1/3,1/3,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  unfold PeriodicTriangulation.triPos
  push_cast
  ring

theorem spoke_injective (T : PeriodicTriangulation) (t : T.F) :
    Function.Injective (fun i : Fin 3 => (T.oppSpoke (t,i)).1) := by
  intro i j he
  by_contra hn
  let u := (T.oppSpoke (t,i)).1
  have ha : T.dualGraph.Adj t u := ⟨i,rfl⟩
  have hs : univ.image (T.triVerts t) ⊆ univ.image (T.triVerts u) := by
    intro v hv
    obtain ⟨a,_,rfl⟩ := mem_image.mp hv
    have hside (b : Fin 3) (hb : (T.oppSpoke (t,b)).1 = u) (hab : a ≠ b) :
        T.triVerts t a ∈ univ.image (T.triVerts u) := by
      rw [← hb]
      have : a = b + 2 ∨ a = b + 1 := by fin_cases a <;> fin_cases b <;> revert hab <;> decide
      rcases this with rfl | rfl
      · exact mem_image.mpr ⟨_,mem_univ _,(opposite T (t,b)).1⟩
      · exact mem_image.mpr ⟨_,mem_univ _,(opposite T (t,b)).2⟩
    by_cases h : a = i
    · exact hside j he.symm (h ▸ hn)
    · exact hside i rfl h
  have heq := eq_of_subset_of_card_le hs (by rw [card_image_of_injective _
    (triangle_inj _ _),card_image_of_injective _ (triangle_inj _ _)])
  have h := bary_mem T t
  rw [heq] at h
  exact Set.disjoint_left.mp (T.openTri_disjoint t u ha.ne) h (bary_mem T u)

theorem occupied_iff (T : PeriodicTriangulation) (ω : T.V → Bool) (d : T.F × Fin 3) :
    T.dualEdgeOfSpoke d ∈ T.occupiedDualEdges ω ↔
      ω (T.triVerts d.1 (d.2 + 1)) ≠ ω (T.triVerts d.1 (d.2 + 2)) := by
  refine ⟨?_,fun h => ⟨d,rfl,h⟩⟩
  rintro ⟨a,he,ha⟩
  have hsame {a b : T.F × Fin 3} (h : a.1 = b.1)
      (h' : (T.oppSpoke a).1 = (T.oppSpoke b).1) : a = b := by
    rcases a with ⟨t,i⟩
    rcases b with ⟨u,j⟩
    change t = u at h
    subst u
    exact Prod.ext rfl (spoke_injective T t h')
  rcases Sym2.eq_iff.mp he with ⟨h,h'⟩ | ⟨h,h'⟩
  · rwa [hsame h h'] at ha
  · have he' : a = T.oppSpoke d := hsame h (by rw [opposite_twice]; exact h')
    rw [he',(opposite T d).1,(opposite T d).2] at ha
    exact ha.symm

theorem all_occupied (hl : T.IsActiveLabel ω l) (ht : T.vertexOnDualSet l.1 t)
    (i : Fin 3) (hi : T.dualEdgeOfSpoke (t,i) ∈ T.occupiedDualEdges ω) :
    T.dualEdgeOfSpoke (t,i) ∈ l.1 := by
  let A := univ.filter fun j : Fin 3 => T.dualEdgeOfSpoke (t,j) ∈ l.1
  let B := univ.filter fun j : Fin 3 => T.dualEdgeOfSpoke (t,j) ∈ T.occupiedDualEdges ω
  obtain ⟨j,hj⟩ := ht
  have hn : A.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have ha : A.card = 2 := (hl.1.2.2.1 t).resolve_left (card_ne_zero.mpr hn)
  have hb : B.card ≤ 2 := by
    have H (f : Fin 3 → Bool) :
        (univ.filter (fun i : Fin 3 => f (i+1) ≠ f (i+2))).card ≤ 2 := by
      rw [card_filter,Fin.sum_univ_three]
      change (if f 1 ≠ f 2 then 1 else 0) + (if f 2 ≠ f 0 then 1 else 0) +
        (if f 0 ≠ f 1 then 1 else 0) ≤ 2
      cases f 0 <;> cases f 1 <;> cases f 2 <;> decide
    unfold B
    simp only [occupied_iff]
    exact H (ω ∘ T.triVerts t)
  have he : A = B := eq_of_subset_of_card_le
    (fun a h => mem_filter.mpr ⟨mem_univ _,hl.2.1 _ (mem_filter.mp h).2⟩) (hb.trans ha.ge)
  have hm : i ∈ A := he.symm ▸ (show i ∈ B from mem_filter.mpr ⟨mem_univ _,hi⟩)
  exact (mem_filter.mp hm).2

theorem incident (hl : T.IsActiveLabel ω l) (he : s(t,u) ∈ l.1) :
    ∃ i, T.dualEdgeOfSpoke (t,i) = s(t,u) := by
  obtain ⟨⟨v,i⟩,hv⟩ := hl.1.2.1 _ he
  rcases Sym2.eq_iff.mp hv with ⟨h,_⟩ | ⟨_,h⟩
  · exact ⟨i,by change v = t at h; subst v; exact hv⟩
  · refine ⟨(T.oppSpoke (v,i)).2,?_⟩
    rw [← h]
    exact (edge_flip T (v,i)).trans (by rwa [h])

theorem wall_subset (hl : T.IsActiveLabel ω l) (hk : T.IsActiveLabel ω k)
    (ht : T.vertexOnDualSet l.1 t) (ht' : T.vertexOnDualSet k.1 t) : l.1 ⊆ k.1 := by
  have hreach (u : T.F) (hu : T.vertexOnDualSet l.1 u) : T.vertexOnDualSet k.1 u := by
    have h := (SimpleGraph.reachable_iff_reflTransGen t u).mp (hl.1.2.2.2 t u ht hu)
    clear hu
    induction h with
    | refl => exact ht'
    | @tail v w _ hadj ih =>
      have he : s(v,w) ∈ l.1 := ((SimpleGraph.fromEdgeSet_adj _).mp hadj).1
      obtain ⟨i,hi⟩ := incident hl he
      have hev := all_occupied hk ih i (hi.symm ▸ hl.2.1 _ he)
      rw [hi,Sym2.eq_swap] at hev
      obtain ⟨j,hj⟩ := incident hk hev
      exact ⟨j,hj.symm ▸ hev⟩
  intro e he
  obtain ⟨⟨u,i⟩,rfl⟩ := hl.1.2.1 _ he
  exact all_occupied hk (hreach u ⟨i,he⟩) i (hl.2.1 _ he)

theorem wall_unique (hl : T.IsActiveLabel ω l) (hk : T.IsActiveLabel ω k)
    (ht : T.vertexOnDualSet l.1 t) (ht' : T.vertexOnDualSet k.1 t) : l.1 = k.1 :=
  Subset.antisymm (wall_subset hl hk ht ht') (wall_subset hk hl ht' ht)

end BulkTransport.Dual

namespace BulkTransport.Dual

open PercolationRSW Finset
open scoped Sym2 Classical

variable {T : PeriodicTriangulation} {ω : T.V → Bool}
  {L : Finset (Sym2 T.F)} {a b d : T.F × Fin 3} {l k : T.Label}

theorem same_symm (h : T.spokeInSameComp L a b) : T.spokeInSameComp L b a := by
  rcases h with ⟨ha,hb,h | ⟨u,v,hu,hv,hu',hv',p⟩⟩
  · exact ⟨hb,ha,Or.inl h.symm⟩
  · exact ⟨hb,ha,Or.inr ⟨v,u,hv,hu,hv',hu',p.symm⟩⟩

theorem same_trans (h : T.spokeInSameComp L a b) (h' : T.spokeInSameComp L b d) :
    T.spokeInSameComp L a d := by
  have ends {x y : T.F × Fin 3} (he : T.dualEdgeOfSpoke x = T.dualEdgeOfSpoke y) (u : T.F) :
      (u = x.1 ∨ u = (T.oppSpoke x).1) ↔ (u = y.1 ∨ u = (T.oppSpoke y).1) := by
    change s(x.1,(T.oppSpoke x).1) = s(y.1,(T.oppSpoke y).1) at he
    rw [← Sym2.mem_iff,he,Sym2.mem_iff]
  refine ⟨h.1,h'.2.1,?_⟩
  rcases h.2.2 with he | ⟨u,v,hu,hv,hu',hv',p⟩
  · rcases h'.2.2 with he' | ⟨v,w,hv,hw,hv',hw',q⟩
    · exact Or.inl (he.trans he')
    · exact Or.inr ⟨v,w,hv,hw,(ends he _).mpr hv',hw',q⟩
  rcases h'.2.2 with he' | ⟨z,w,hz,hw,hz',hw',q⟩
  · exact Or.inr ⟨u,v,hu,hv,hu',(ends he' _).mp hv',p⟩
  refine Or.inr ⟨u,w,hu,hw,hu',hw',p.trans (SimpleGraph.Reachable.trans ?_ q)⟩
  rcases hv' with rfl | rfl <;> rcases hz' with rfl | rfl
  · exact .refl _
  · exact SimpleGraph.Adj.reachable ⟨b.2,rfl⟩
  · exact SimpleGraph.Adj.reachable ⟨(T.oppSpoke b).2,congrArg Prod.fst (opposite_twice T b)⟩
  · exact .refl _

theorem component (hl : T.IsActiveLabel ω l) (hd : d ∈ l.2) :
    l.2 = {x | T.spokeInSameComp l.1 d x} := by
  obtain ⟨a,_,ha⟩ := hl.2.2
  rw [ha] at hd ⊢
  ext x
  exact ⟨same_trans (same_symm hd),same_trans hd⟩

theorem face_unique (hl : T.IsActiveLabel ω l) (hk : T.IsActiveLabel ω k)
    {t : T.F} (ht : t ∈ faces T l) (ht' : t ∈ faces T k) : l = k := by
  obtain ⟨h,j,hj,hj'⟩ := faces_iff.mp ht
  obtain ⟨h',i,hi,hi'⟩ := faces_iff.mp ht'
  have he := wall_unique hl hk h h'
  have hji : i = j := by
    let A := univ.filter fun u : Fin 3 => T.dualEdgeOfSpoke (t,u) ∈ l.1
    obtain ⟨a,ha⟩ := h
    have hn : A.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
    have hc : A.card = 2 := (hl.1.2.2.1 t).resolve_left (card_ne_zero.mpr hn)
    obtain ⟨b,hb⟩ := card_eq_one.mp (show (univ \ A).card = 1 by
      rw [card_sdiff_of_subset (subset_univ _),hc]; decide)
    have hu (u) (hm : T.dualEdgeOfSpoke (t,u) ∉ l.1) : u = b := by
      apply mem_singleton.mp
      rw [← hb]
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => hm (mem_filter.mp h).2⟩
    exact (hu i (he.symm ▸ hi)).trans (hu j hj).symm
  subst i
  exact Prod.ext he (by rw [component hl hj',component hk hi',he])

theorem active_of_Z {t : T.F} (hz : T.Zval ω l t ≠ 0) :
    T.IsActiveLabel ω l ∧ t ∈ faces T l := by
  have h : T.IsActiveLabel ω l := by
    by_contra hn
    exact hz (by simp [PeriodicTriangulation.Zval,hn])
  exact ⟨h,by_contra fun ht => hz (zero_untagged h ht)⟩

theorem finite_labels (T : PeriodicTriangulation) (ω : T.V → Bool) (s : Finset T.F) :
    ∃ A : Finset T.Label, ∀ l ∉ A, ∀ t ∈ s, T.Zval ω l t = 0 := by
  let U (t : T.F) := {l : T.Label | T.Zval ω l t ≠ 0}
  have hf (t : T.F) : (U t).Finite := by
    apply Set.Subsingleton.finite
    intro l hl k hk
    exact face_unique (active_of_Z hl).1 (active_of_Z hk).1
      (active_of_Z hl).2 (active_of_Z hk).2
  let h := s.finite_toSet.biUnion (fun t _ => hf t)
  refine ⟨h.toFinset,fun l hl t ht => ?_⟩
  by_contra hn
  exact hl (h.mem_toFinset.mpr (Set.mem_iUnion₂.mpr ⟨t,ht,hn⟩))

/-- Both fields vanish off the same finite set of labels. -/
theorem field_support {s : Finset T.F} {g : T.F → ℂ} (hg : ∀ t ∉ s, g t = 0)
    (ω : T.V → Bool) :
    ∃ A : Finset T.Label, ∀ l ∉ A, T.UfieldInf g ω l = 0 ∧ T.QfieldInf g ω l = 0 := by
  obtain ⟨A,hA⟩ := finite_labels T ω s
  refine ⟨A,fun l hl => ?_⟩
  constructor <;> refine (tsum_eq_sum (s := ∅) ?_).trans (sum_empty) <;>
    intro t _ <;> by_cases ht : t ∈ s
  · simp [hA l hl t ht]
  · simp [hg t ht]
  · simp [hA l hl t ht]
  · simp [hg t ht]

end BulkTransport.Dual

namespace BulkTransport

open PercolationRSW MeasureTheory Finset
open scoped Classical

noncomputable section

variable {T : PeriodicTriangulation} {s : Finset T.F} {g : T.F → ℂ}

/-- A zero deterministic energy makes the random field identically zero.
A positive deterministic energy forces integrability by the identity. -/
private theorem integrable_from_identity {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → ℝ} {f : I → ℂ} {u : Finset I} (hf : ∀ i ∉ u, f i = 0)
    (hid : ∫ ω, A ω ∂μ = (3/4) * ∑' i, ‖f i‖ ^ 2)
    (hz : (∀ i, f i = 0) → ∀ ω, A ω = 0) : Integrable A μ := by
  by_contra hn
  rw [integral_undef hn] at hid
  have he : (∑' i, ‖f i‖ ^ 2) = 0 := by linarith
  have hs : Summable fun i => ‖f i‖ ^ 2 :=
    summable_of_ne_finset_zero (s := u) (fun i hi => by simp [hf i hi])
  have h : ∀ i, f i = 0 := by
    intro i
    have hle := hs.le_tsum i (fun _ _ => sq_nonneg _)
    rw [he] at hle
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (f i)])
  exact hn (by rw [show A = fun _ => 0 from funext (hz h)]; exact integrable_zero _ _ _)

theorem plane_integrable_parts (hb : InfiniteVolumeBesselStatement T)
    (hg : ∀ t ∉ s, g t = 0) :
    Integrable (fun ω => ∑' l, ‖T.UfieldInf g ω l‖ ^ 2) T.critMeasure ∧
    Integrable (fun ω => ∑' l, ‖T.QfieldInf g ω l‖ ^ 2) T.critMeasure := by
  have hs : Summable fun t => ‖g t‖ ^ 2 :=
    summable_of_ne_finset_zero (s := s) fun t ht => by simp [hg t ht]
  obtain ⟨hu,hq,_⟩ := hb.2.1 g g hs hs
  constructor
  · apply integrable_from_identity (u := s) (f := fun t => g t * pCoeff (T.triPos t))
      (fun t ht => by simp [hg t ht]) hu
    intro h ω
    simp [PeriodicTriangulation.UfieldInf,h]
  · apply integrable_from_identity (u := s) (f := fun t => g t * qCoeff (T.triPos t))
      (fun t ht => by simp [hg t ht]) hq
    intro h ω
    simp [PeriodicTriangulation.QfieldInf,h]


end
end BulkTransport
