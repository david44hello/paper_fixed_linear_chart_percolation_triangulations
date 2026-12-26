module

public import PercolationRSW.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Concrete Compiled Examples

Constructs explicit, non-vacuous witnesses satisfying every field of our core structures:
1. `tetrahedronTriangulation : FiniteSphericalTriangulation` — the regular tetrahedron `K₄`
   with `|V| = 4`, `|E| = 6`, `|F| = 4`, `4 + 4 = 6 + 2`.
2. `regularTriangularLattice : PeriodicTriangulation` — the regular triangular lattice
   `Λ = ℤ · 1 + ℤ · e^{iπ/3}` with two equilateral triangles per fundamental domain.
-/

namespace PercolationRSW

/-! ### 1. Regular Tetrahedron `K₄` as a `FiniteSphericalTriangulation` -/

def tetraVerts : Fin 4 → Fin 3 → Fin 4
  | 0 => ![1, 2, 3]
  | 1 => ![0, 3, 2]
  | 2 => ![0, 1, 3]
  | 3 => ![0, 2, 1]

def tetraOppSpoke : Fin 4 × Fin 3 → Fin 4 × Fin 3
  | (0, 0) => (1, 0)
  | (1, 0) => (0, 0)
  | (0, 1) => (2, 0)
  | (2, 0) => (0, 1)
  | (0, 2) => (3, 0)
  | (3, 0) => (0, 2)
  | (1, 1) => (3, 2)
  | (3, 2) => (1, 1)
  | (1, 2) => (2, 1)
  | (2, 1) => (1, 2)
  | (2, 2) => (3, 1)
  | (3, 1) => (2, 2)

/-- The regular tetrahedron `K₄` as a concrete `FiniteSphericalTriangulation`. -/
def tetrahedronTriangulation : FiniteSphericalTriangulation where
  V := Fin 4
  G := ⊤
  connectedG := by
    refine ⟨fun u v => ?_⟩
    by_cases h : u = v
    · subst h; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable h
  F := Fin 4
  verts := tetraVerts
  verts_injective := by decide
  verts_adj := by decide
  oppSpoke := tetraOppSpoke
  oppSpoke_invol := by decide
  oppSpoke_ne_face := by decide
  oppSpoke_verts_1 := by decide
  oppSpoke_verts_2 := by decide
  spoke_injective := by decide
  edge_covered := by decide
  oriented_edge_unique := by decide
  dual_connected := by
    refine ⟨fun t u => ?_⟩
    by_cases h : t = u
    · subst h; exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.fromRel_adj]
      refine ⟨h, Or.inl ?_⟩
      revert t u h
      decide
  euler_sphere := by decide

/-! ### 2. Regular Triangular Lattice `ℤ + ℤ e^{iπ/3}` as a `PeriodicTriangulation` -/

noncomputable def hexV2 : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

noncomputable def hexPos (v : ℤ × ℤ) : ℂ :=
  (v.1 : ℂ) + (v.2 : ℂ) * hexV2

/-- Extract lattice coordinates `(x, y)` such that `z = x * 1 + y * hexV2`. -/
noncomputable def hexCoordY (z : ℂ) : ℝ := z.im / (Real.sqrt 3 / 2)
noncomputable def hexCoordX (z : ℂ) : ℝ := z.re - hexCoordY z / 2

lemma hexCoord_pos (v : ℤ × ℤ) :
    hexCoordX (hexPos v) = v.1 ∧ hexCoordY (hexPos v) = v.2 := by
  have h3 : (Real.sqrt 3 / 2 : ℝ) ≠ 0 := by positivity
  have hre : (hexPos v).re = (v.1 : ℝ) + (v.2 : ℝ) * (1 / 2) := by
    simp [hexPos, hexV2]
  have him : (hexPos v).im = (v.2 : ℝ) * (Real.sqrt 3 / 2) := by
    simp [hexPos, hexV2]
  have hy : hexCoordY (hexPos v) = (v.2 : ℝ) := by
    simp [hexCoordY, him, h3]
  refine ⟨?_, hy⟩
  simp only [hexCoordX, hre, hy]
  ring

private lemma hexCoord_linear (a b c : ℝ) (u v w : ℂ) :
    hexCoordX ((a : ℂ) * u + (b : ℂ) * v + (c : ℂ) * w) =
      a * hexCoordX u + b * hexCoordX v + c * hexCoordX w ∧
    hexCoordY ((a : ℂ) * u + (b : ℂ) * v + (c : ℂ) * w) =
      a * hexCoordY u + b * hexCoordY v + c * hexCoordY w := by
  have hy : hexCoordY ((a : ℂ) * u + (b : ℂ) * v + (c : ℂ) * w) =
      a * hexCoordY u + b * hexCoordY v + c * hexCoordY w := by
    simp [hexCoordY]
    ring
  refine ⟨?_, hy⟩
  simp only [hexCoordX, hy, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

private lemma hexCoord_seg (t : ℝ) (u v : ℂ) :
    hexCoordX (((1 - t : ℝ) : ℂ) * u + (t : ℂ) * v) =
      (1 - t) * hexCoordX u + t * hexCoordX v ∧
    hexCoordY (((1 - t : ℝ) : ℂ) * u + (t : ℂ) * v) =
      (1 - t) * hexCoordY u + t * hexCoordY v := by
  have hy : hexCoordY (((1 - t : ℝ) : ℂ) * u + (t : ℂ) * v) =
      (1 - t) * hexCoordY u + t * hexCoordY v := by
    simp [hexCoordY]
    ring
  refine ⟨?_, hy⟩
  simp only [hexCoordX, hy, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

lemma hexPos_injective : Function.Injective hexPos := by
  intro u v huv
  have hu := hexCoord_pos u
  have hv := hexCoord_pos v
  rw [huv] at hu
  have h1 : (u.1 : ℝ) = (v.1 : ℝ) := by linarith
  have h2 : (u.2 : ℝ) = (v.2 : ℝ) := by linarith
  exact Prod.ext (Int.cast_injective h1) (Int.cast_injective h2)

def hexAdj (u v : ℤ × ℤ) : Prop :=
  let dx := v.1 - u.1
  let dy := v.2 - u.2
  (dx = 1 ∧ dy = 0) ∨ (dx = -1 ∧ dy = 0) ∨
  (dx = 0 ∧ dy = 1) ∨ (dx = 0 ∧ dy = -1) ∨
  (dx = 1 ∧ dy = -1) ∨ (dx = -1 ∧ dy = 1)

def hexGraph : SimpleGraph (ℤ × ℤ) where
  Adj := hexAdj
  symm := ⟨fun u v h => by
    unfold hexAdj at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩
  loopless := ⟨fun u h => by
    unfold hexAdj at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Two triangles per cell `(a, b)`:
- `false` (up-triangle): `(a, b), (a+1, b), (a, b+1)`
- `true` (down-triangle): `(a+1, b+1), (a, b+1), (a+1, b)` -/
def hexTriVerts (t : (ℤ × ℤ) × Bool) : Fin 3 → ℤ × ℤ :=
  match t.2 with
  | false => ![t.1, (t.1.1 + 1, t.1.2), (t.1.1, t.1.2 + 1)]
  | true => ![(t.1.1 + 1, t.1.2 + 1), (t.1.1, t.1.2 + 1), (t.1.1 + 1, t.1.2)]

/-- The regular triangular lattice `ℤ + ℤ e^{iπ/3}` satisfies every field
of `PeriodicTriangulation` (Definition 2.1). -/
noncomputable def regularTriangularLattice : PeriodicTriangulation where
  V := ℤ × ℤ
  G := hexGraph
  pos := hexPos
  pos_injective := hexPos_injective
  F := (ℤ × ℤ) × Bool
  triVerts := hexTriVerts
  tri_adj := by
    intro ⟨⟨a, b⟩, dir⟩ i j hij
    cases dir <;> fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | (dsimp [hexGraph, hexAdj, hexTriVerts]; omega)
  tri_pos_area := by
    intro ⟨⟨a, b⟩, dir⟩
    have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    cases dir <;>
    · simp only [triSignedArea, hexTriVerts, hexPos, hexV2, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
      push_cast
      linarith
  openTri_disjoint := by
    intro ⟨⟨a₁, b₁⟩, d₁⟩ ⟨⟨a₂, b₂⟩, d₂⟩ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rcases hz₁ with ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
    rcases hz₂ with ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, hzEq⟩
    have hc₁ := hexCoord_linear α₁ β₁ γ₁ (hexPos (hexTriVerts ((a₁, b₁), d₁) 0))
      (hexPos (hexTriVerts ((a₁, b₁), d₁) 1)) (hexPos (hexTriVerts ((a₁, b₁), d₁) 2))
    have hc₂ := hexCoord_linear α₂ β₂ γ₂ (hexPos (hexTriVerts ((a₂, b₂), d₂) 0))
      (hexPos (hexTriVerts ((a₂, b₂), d₂) 1)) (hexPos (hexTriVerts ((a₂, b₂), d₂) 2))
    rw [hzEq] at hc₁
    have hx := hc₁.1.symm.trans hc₂.1
    have hy := hc₁.2.symm.trans hc₂.2
    have hint : ∀ m n : ℤ, (m : ℝ) < (n : ℝ) + 1 → (n : ℝ) < (m : ℝ) + 1 → m = n := by
      intro m n hmn hnm
      exact Int.le_antisymm
        (Int.lt_add_one_iff.mp (by exact_mod_cast hmn))
        (Int.lt_add_one_iff.mp (by exact_mod_cast hnm))
    cases d₁ <;> cases d₂ <;>
    · simp only [hexTriVerts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hexCoord_pos] at hx hy
      push_cast at hx hy
      first
      | (have hx' : (a₁ : ℝ) + β₁ = (a₂ : ℝ) + β₂ := by
           linear_combination hx - (a₁ : ℝ) * hsum₁ + (a₂ : ℝ) * hsum₂
         have hy' : (b₁ : ℝ) + γ₁ = (b₂ : ℝ) + γ₂ := by
           linear_combination hy - (b₁ : ℝ) * hsum₁ + (b₂ : ℝ) * hsum₂
         have ha : a₁ = a₂ := hint a₁ a₂ (by linarith) (by linarith)
         have hb : b₁ = b₂ := hint b₁ b₂ (by linarith) (by linarith)
         subst ha; subst hb; exact hne rfl)
      | (have hx' : (a₁ : ℝ) + β₁ = (a₂ : ℝ) + (1 - β₂) := by
           linear_combination hx - (a₁ : ℝ) * hsum₁ + ((a₂ : ℝ) + 1) * hsum₂
         have hy' : (b₁ : ℝ) + γ₁ = (b₂ : ℝ) + (1 - γ₂) := by
           linear_combination hy - (b₁ : ℝ) * hsum₁ + ((b₂ : ℝ) + 1) * hsum₂
         have ha : a₁ = a₂ := hint a₁ a₂ (by linarith) (by linarith)
         have hb : b₁ = b₂ := hint b₁ b₂ (by linarith) (by linarith)
         subst ha; subst hb; linarith)
      | (have hx' : (a₁ : ℝ) + (1 - β₁) = (a₂ : ℝ) + β₂ := by
           linear_combination hx - ((a₁ : ℝ) + 1) * hsum₁ + (a₂ : ℝ) * hsum₂
         have hy' : (b₁ : ℝ) + (1 - γ₁) = (b₂ : ℝ) + γ₂ := by
           linear_combination hy - ((b₁ : ℝ) + 1) * hsum₁ + (b₂ : ℝ) * hsum₂
         have ha : a₁ = a₂ := hint a₁ a₂ (by linarith) (by linarith)
         have hb : b₁ = b₂ := hint b₁ b₂ (by linarith) (by linarith)
         subst ha; subst hb; linarith)
      | (have hx' : (a₁ : ℝ) + (1 - β₁) = (a₂ : ℝ) + (1 - β₂) := by
           linear_combination hx - ((a₁ : ℝ) + 1) * hsum₁ + ((a₂ : ℝ) + 1) * hsum₂
         have hy' : (b₁ : ℝ) + (1 - γ₁) = (b₂ : ℝ) + (1 - γ₂) := by
           linear_combination hy - ((b₁ : ℝ) + 1) * hsum₁ + ((b₂ : ℝ) + 1) * hsum₂
         have ha : a₁ = a₂ := hint a₁ a₂ (by linarith) (by linarith)
         have hb : b₁ = b₂ := hint b₁ b₂ (by linarith) (by linarith)
         subst ha; subst hb; exact hne rfl)
  closedTri_cover := by
    intro z
    set y := hexCoordY z
    set x := hexCoordX z
    set a : ℤ := ⌊x⌋
    set b : ℤ := ⌊y⌋
    set fx : ℝ := x - a
    set fy : ℝ := y - b
    have hfx0 : 0 ≤ fx := sub_nonneg.mpr (Int.floor_le x)
    have hfx1 : fx < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
    have hfy0 : 0 ≤ fy := sub_nonneg.mpr (Int.floor_le y)
    have hfy1 : fy < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one y)
    have hz_eq : z = (x : ℂ) + (y : ℂ) * hexV2 := by
      have h3 : (Real.sqrt 3 / 2 : ℝ) ≠ 0 := by positivity
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          zero_mul, sub_zero, hexV2, x, y, hexCoordX, hexCoordY]
        ring
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          zero_mul, add_zero, zero_add, hexV2, x, y, hexCoordY]
        exact (div_mul_cancel₀ z.im h3).symm
    by_cases hsum : fx + fy ≤ 1
    · refine ⟨((a, b), false), 1 - fx - fy, fx, fy, by linarith, hfx0, hfy0, by ring, ?_⟩
      change z = ((1 - fx - fy : ℝ) : ℂ) * hexPos (a, b) +
        (fx : ℂ) * hexPos (a + 1, b) + (fy : ℂ) * hexPos (a, b + 1)
      simp only [hexPos]
      rw [hz_eq]
      have hx : (x : ℂ) = (a : ℂ) + (fx : ℂ) := by
        have : x = (a : ℝ) + fx := by ring
        exact_mod_cast this
      have hy : (y : ℂ) = (b : ℂ) + (fy : ℂ) := by
        have : y = (b : ℝ) + fy := by ring
        exact_mod_cast this
      rw [hx, hy]
      push_cast
      ring
    · refine ⟨((a, b), true), fx + fy - 1, 1 - fx, 1 - fy, by linarith, by linarith, by linarith,
        by ring, ?_⟩
      change z = ((fx + fy - 1 : ℝ) : ℂ) * hexPos (a + 1, b + 1) +
        ((1 - fx : ℝ) : ℂ) * hexPos (a, b + 1) + ((1 - fy : ℝ) : ℂ) * hexPos (a + 1, b)
      simp only [hexPos]
      rw [hz_eq]
      have hx : (x : ℂ) = (a : ℂ) + (fx : ℂ) := by
        have : x = (a : ℝ) + fx := by ring
        exact_mod_cast this
      have hy : (y : ℂ) = (b : ℂ) + (fy : ℂ) := by
        have : y = (b : ℝ) + fy := by ring
        exact_mod_cast this
      rw [hx, hy]
      push_cast
      ring
  edges_planar := by
    -- Normalize each undirected edge to one of the 3 positive directions: (1,0), (0,1), (-1,1)
    have hnorm : ∀ u v : ℤ × ℤ, hexGraph.Adj u v →
        ∃ a b : ℤ × ℤ, s(a, b) = s(u, v) ∧ openSeg (hexPos a) (hexPos b) = openSeg (hexPos u) (hexPos v) ∧
          ((b.1 - a.1 = 1 ∧ b.2 - a.2 = 0) ∨ (b.1 - a.1 = 0 ∧ b.2 - a.2 = 1) ∨
           (b.1 - a.1 = -1 ∧ b.2 - a.2 = 1)) := by
      intro u v h
      have hsym : openSeg (hexPos v) (hexPos u) = openSeg (hexPos u) (hexPos v) := by
        ext p; constructor
        · rintro ⟨t, ht0, ht1, rfl⟩
          exact ⟨1 - t, by linarith, by linarith, by push_cast; ring⟩
        · rintro ⟨t, ht0, ht1, rfl⟩
          exact ⟨1 - t, by linarith, by linarith, by push_cast; ring⟩
      unfold hexGraph hexAdj at h; dsimp only at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨u, v, rfl, rfl, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨v, u, Sym2.eq_swap, hsym, Or.inl ⟨by omega, by omega⟩⟩
      · exact ⟨u, v, rfl, rfl, Or.inr (Or.inl ⟨h1, h2⟩)⟩
      · exact ⟨v, u, Sym2.eq_swap, hsym, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
      · exact ⟨v, u, Sym2.eq_swap, hsym, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩
      · exact ⟨u, v, rfl, rfl, Or.inr (Or.inr ⟨h1, h2⟩)⟩
    intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    rcases hnorm u₁ v₁ h₁ with ⟨a₁, b₁, hs₁, ho₁, hd₁⟩
    rcases hnorm u₂ v₂ h₂ with ⟨a₂, b₂, hs₂, ho₂, hd₂⟩
    rw [← ho₁, ← ho₂, Set.disjoint_left]
    intro p hp₁ hp₂
    rcases hp₁ with ⟨t₁, ht₁0, ht₁1, rfl⟩
    rcases hp₂ with ⟨t₂, ht₂0, ht₂1, hpEq⟩
    have hc₁ := hexCoord_seg t₁ (hexPos a₁) (hexPos b₁)
    have hc₂ := hexCoord_seg t₂ (hexPos a₂) (hexPos b₂)
    rw [hpEq] at hc₁
    rw [(hexCoord_pos a₁).1, (hexCoord_pos b₁).1, (hexCoord_pos a₁).2, (hexCoord_pos b₁).2] at hc₁
    rw [(hexCoord_pos a₂).1, (hexCoord_pos b₂).1, (hexCoord_pos a₂).2, (hexCoord_pos b₂).2] at hc₂
    have hx := hc₁.1.symm.trans hc₂.1
    have hy := hc₁.2.symm.trans hc₂.2
    have hne' : s(a₁, b₁) ≠ s(a₂, b₂) := by rwa [hs₁, hs₂]
    have hint : ∀ m n : ℤ, (m : ℝ) < (n : ℝ) + 1 → (n : ℝ) < (m : ℝ) + 1 → m = n := by
      intro m n hmn hnm
      exact Int.le_antisymm
        (Int.lt_add_one_iff.mp (by exact_mod_cast hmn))
        (Int.lt_add_one_iff.mp (by exact_mod_cast hnm))
    have hno : ∀ k : ℤ, ∀ t : ℝ, 0 < t → t < 1 → (k : ℝ) ≠ t := by
      intro k t ht0 ht1 hkt
      have hk0 : (0 : ℤ) < k := by exact_mod_cast (hkt ▸ ht0)
      have hk1 : k < 1 := by exact_mod_cast (hkt ▸ ht1)
      omega
    rcases hd₁ with ⟨h1x, h1y⟩ | ⟨h1x, h1y⟩ | ⟨h1x, h1y⟩ <;>
    rcases hd₂ with ⟨h2x, h2y⟩ | ⟨h2x, h2y⟩ | ⟨h2x, h2y⟩
    · rw [show (b₁.1 : ℝ) = a₁.1 + 1 from by exact_mod_cast (by omega : b₁.1 = a₁.1 + 1),
          show (b₂.1 : ℝ) = a₂.1 + 1 from by exact_mod_cast (by omega : b₂.1 = a₂.1 + 1)] at hx
      rw [show (b₁.2 : ℝ) = a₁.2 from by exact_mod_cast (by omega : b₁.2 = a₁.2),
          show (b₂.2 : ℝ) = a₂.2 from by exact_mod_cast (by omega : b₂.2 = a₂.2)] at hy
      have ha1 : a₁.1 = a₂.1 := hint _ _ (by linarith) (by linarith)
      have ha2 : a₁.2 = a₂.2 := Int.cast_injective (by linear_combination hy)
      have ha : a₁ = a₂ := Prod.ext ha1 ha2
      have hb : b₁ = b₂ := Prod.ext (by omega) (by omega)
      exact hne' (by rw [ha, hb])
    · rw [show (b₁.2 : ℝ) = a₁.2 from by exact_mod_cast (by omega : b₁.2 = a₁.2),
          show (b₂.2 : ℝ) = a₂.2 + 1 from by exact_mod_cast (by omega : b₂.2 = a₂.2 + 1)] at hy
      exact hno (a₁.2 - a₂.2) t₂ ht₂0 ht₂1 (by push_cast; linarith)
    · rw [show (b₁.2 : ℝ) = a₁.2 from by exact_mod_cast (by omega : b₁.2 = a₁.2),
          show (b₂.2 : ℝ) = a₂.2 + 1 from by exact_mod_cast (by omega : b₂.2 = a₂.2 + 1)] at hy
      exact hno (a₁.2 - a₂.2) t₂ ht₂0 ht₂1 (by push_cast; linarith)
    · rw [show (b₁.2 : ℝ) = a₁.2 + 1 from by exact_mod_cast (by omega : b₁.2 = a₁.2 + 1),
          show (b₂.2 : ℝ) = a₂.2 from by exact_mod_cast (by omega : b₂.2 = a₂.2)] at hy
      exact hno (a₂.2 - a₁.2) t₁ ht₁0 ht₁1 (by push_cast; linarith)
    · rw [show (b₁.1 : ℝ) = a₁.1 from by exact_mod_cast (by omega : b₁.1 = a₁.1),
          show (b₂.1 : ℝ) = a₂.1 from by exact_mod_cast (by omega : b₂.1 = a₂.1)] at hx
      rw [show (b₁.2 : ℝ) = a₁.2 + 1 from by exact_mod_cast (by omega : b₁.2 = a₁.2 + 1),
          show (b₂.2 : ℝ) = a₂.2 + 1 from by exact_mod_cast (by omega : b₂.2 = a₂.2 + 1)] at hy
      have ha1 : a₁.1 = a₂.1 := Int.cast_injective (by linear_combination hx)
      have ha2 : a₁.2 = a₂.2 := hint _ _ (by linarith) (by linarith)
      have ha : a₁ = a₂ := Prod.ext ha1 ha2
      have hb : b₁ = b₂ := Prod.ext (by omega) (by omega)
      exact hne' (by rw [ha, hb])
    · rw [show (b₁.1 : ℝ) = a₁.1 from by exact_mod_cast (by omega : b₁.1 = a₁.1),
          show (b₂.1 : ℝ) = a₂.1 - 1 from by exact_mod_cast (by omega : b₂.1 = a₂.1 - 1)] at hx
      exact hno (a₂.1 - a₁.1) t₂ ht₂0 ht₂1 (by push_cast; linarith)
    · rw [show (b₁.2 : ℝ) = a₁.2 + 1 from by exact_mod_cast (by omega : b₁.2 = a₁.2 + 1),
          show (b₂.2 : ℝ) = a₂.2 from by exact_mod_cast (by omega : b₂.2 = a₂.2)] at hy
      exact hno (a₂.2 - a₁.2) t₁ ht₁0 ht₁1 (by push_cast; linarith)
    · rw [show (b₁.1 : ℝ) = a₁.1 - 1 from by exact_mod_cast (by omega : b₁.1 = a₁.1 - 1),
          show (b₂.1 : ℝ) = a₂.1 from by exact_mod_cast (by omega : b₂.1 = a₂.1)] at hx
      exact hno (a₁.1 - a₂.1) t₁ ht₁0 ht₁1 (by push_cast; linarith)
    · rw [show (b₁.1 : ℝ) = a₁.1 - 1 from by exact_mod_cast (by omega : b₁.1 = a₁.1 - 1),
          show (b₂.1 : ℝ) = a₂.1 - 1 from by exact_mod_cast (by omega : b₂.1 = a₂.1 - 1)] at hx
      rw [show (b₁.2 : ℝ) = a₁.2 + 1 from by exact_mod_cast (by omega : b₁.2 = a₁.2 + 1),
          show (b₂.2 : ℝ) = a₂.2 + 1 from by exact_mod_cast (by omega : b₂.2 = a₂.2 + 1)] at hy
      have ha1 : a₁.1 = a₂.1 := hint _ _ (by linarith) (by linarith)
      have ha2 : a₁.2 = a₂.2 := hint _ _ (by linarith) (by linarith)
      have ha : a₁ = a₂ := Prod.ext ha1 ha2
      have hb : b₁ = b₂ := Prod.ext (by omega) (by omega)
      exact hne' (by rw [ha, hb])
  edge_two_faces := by
    intro ⟨a, b⟩ ⟨c, d⟩ h
    unfold hexGraph hexAdj at h
    dsimp only at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨(((a, b), false), 2), ?_, ?_⟩
      · dsimp [hexTriVerts]; exact ⟨rfl, Prod.ext (by omega) (by omega)⟩
      · rintro ⟨⟨⟨x, y⟩, dir⟩, j⟩ ⟨hj1, hj2⟩
        cases dir <;> fin_cases j <;>
          (dsimp [hexTriVerts] at hj1 hj2; simp only [Prod.mk.injEq] at hj1 hj2)
        all_goals try omega
        ext <;> dsimp <;> omega
    · refine ⟨(((c, d - 1), true), 2), ?_, ?_⟩
      · dsimp [hexTriVerts]; exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩
      · rintro ⟨⟨⟨x, y⟩, dir⟩, j⟩ ⟨hj1, hj2⟩
        cases dir <;> fin_cases j <;>
          (dsimp [hexTriVerts] at hj1 hj2; simp only [Prod.mk.injEq] at hj1 hj2)
        all_goals try omega
        ext <;> dsimp <;> omega
    · refine ⟨(((a - 1, b), true), 1), ?_, ?_⟩
      · dsimp [hexTriVerts]; exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩
      · rintro ⟨⟨⟨x, y⟩, dir⟩, j⟩ ⟨hj1, hj2⟩
        cases dir <;> fin_cases j <;>
          (dsimp [hexTriVerts] at hj1 hj2; simp only [Prod.mk.injEq] at hj1 hj2)
        all_goals try omega
        ext <;> dsimp <;> omega
    · refine ⟨(((c, d), false), 1), ?_, ?_⟩
      · dsimp [hexTriVerts]; exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩
      · rintro ⟨⟨⟨x, y⟩, dir⟩, j⟩ ⟨hj1, hj2⟩
        cases dir <;> fin_cases j <;>
          (dsimp [hexTriVerts] at hj1 hj2; simp only [Prod.mk.injEq] at hj1 hj2)
        all_goals try omega
        ext <;> dsimp <;> omega
    · refine ⟨(((a, b - 1), true), 0), ?_, ?_⟩
      · dsimp [hexTriVerts]; exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩
      · rintro ⟨⟨⟨x, y⟩, dir⟩, j⟩ ⟨hj1, hj2⟩
        cases dir <;> fin_cases j <;>
          (dsimp [hexTriVerts] at hj1 hj2; simp only [Prod.mk.injEq] at hj1 hj2)
        all_goals try omega
        ext <;> dsimp <;> omega
    · refine ⟨(((c, b), false), 0), ?_, ?_⟩
      · dsimp [hexTriVerts]; exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩
      · rintro ⟨⟨⟨x, y⟩, dir⟩, j⟩ ⟨hj1, hj2⟩
        cases dir <;> fin_cases j <;>
          (dsimp [hexTriVerts] at hj1 hj2; simp only [Prod.mk.injEq] at hj1 hj2)
        all_goals try omega
        ext <;> dsimp <;> omega
  v₁ := 1
  v₂ := hexV2
  lattice_indep := by
    simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, sub_zero]
    have : hexV2.im = Real.sqrt 3 / 2 := rfl
    rw [this]
    positivity
  shiftV := fun a v => (a.1 + v.1, a.2 + v.2)
  shiftV_zero := fun ⟨_, _⟩ => by simp
  shiftV_add := fun ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ => by ext <;> dsimp <;> omega
  shiftV_pos := fun ⟨a1, a2⟩ ⟨v1, v2⟩ => by
    simp only [hexPos, Int.cast_add]
    ring
  shiftV_adj := fun ⟨a1, a2⟩ ⟨u1, u2⟩ ⟨v1, v2⟩ => by
    change hexAdj (a1 + u1, a2 + u2) (a1 + v1, a2 + v2) ↔ hexAdj (u1, u2) (v1, v2)
    unfold hexAdj
    constructor <;> intro h <;>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  shiftF := fun a t => ((a.1 + t.1.1, a.2 + t.1.2), t.2)
  shiftF_zero := fun ⟨⟨_, _⟩, _⟩ => by simp
  shiftF_add := fun ⟨_, _⟩ ⟨_, _⟩ ⟨⟨_, _⟩, _⟩ => by
    ext <;> dsimp <;> omega
  shiftF_verts := fun ⟨a1, a2⟩ ⟨⟨x, y⟩, dir⟩ j => by
    cases dir <;> fin_cases j <;> dsimp [hexTriVerts] <;> ext <;> dsimp <;> omega
  fundFaces := {((0, 0), false), ((0, 0), true)}
  fundFaces_nonempty := ⟨((0, 0), false), by simp⟩
  fundFaces_tile := by
    intro ⟨⟨x, y⟩, dir⟩
    refine ⟨((x, y), ((0, 0), dir)), ?_, ?_⟩
    · cases dir <;> simp
    · rintro ⟨⟨a1, a2⟩, ⟨⟨u1, u2⟩, d⟩⟩ ⟨hmem, heq⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem heq ⊢
      rcases hmem with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ <;>
        exact ⟨⟨by omega, by omega⟩, ⟨⟨rfl, rfl⟩, by simpa using heq.2⟩⟩

end PercolationRSW
