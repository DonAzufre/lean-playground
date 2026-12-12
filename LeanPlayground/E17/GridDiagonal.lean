module

public import LeanPlayground.E17.GridSquare
public import LeanPlayground.E17.GridRectangle
public import LeanPlayground.E17.OrthogonalTerms
public import LeanPlayground.E17.GridRun

/-!
# From a perfect LOCC continuation to a scalar plan at a square

Orthogonal columns turn the four orientations of a supported rectangle
into orthogonal Schmidt terms. The maximal-weight bound therefore gives
all the inequalities required by the square construction.
-/
@[expose] public noncomputable section
namespace E17.Grid
open Matrix

variable {H : Type} [Fintype H] {A B : Matrix H Site ℂ}

def Orthogonal (A : Matrix H Site ℂ) : Prop :=
  ∀ x y : G, x ≠ y → (Aᴴ * A) (site x) (site y) = 0

private def column (A : Matrix H Site ℂ) (x : G) : H → ℂ := A.col (site x)

private theorem col_orth (ha : Orthogonal A) (x y : G) (h : x ≠ y) :
    star (column A x) ⬝ᵥ column A y = 0 :=
  ha x y h

private theorem sq_col (A : Matrix H Site ℂ) (x : G) : sqLen (column A x) = weights A x := rfl

private theorem sq_neg (v : H → ℂ) : sqLen (-v) = sqLen v := by
  simp [sqLen, dotProduct]

omit [Fintype H] in
private theorem single_term (A B : Matrix H Site ℂ) (x y : G) :
    A * Matrix.single (site x) (site y) (1 : ℂ) * Bᵀ =
      vecMulVec (column A x) (column B y) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_eq_single (site y)]
  · rw [Matrix.mul_single_apply_same, mul_one]
    rfl
  · intro z hz
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hz, zero_mul]

variable [DecidableEq H] {S : Bi (Fin 2)}

theorem diagonal_balance (h : Run (Fin 2) (act A B (copies 3 2)) S)
    (he : S.trace.re * 2 = overlap S) (ha : Orthogonal A) (hb : Orthogonal B) :
    Balanced (weights A) (weights B) := by
  intro i j a b hij hab
  let u : Fin 4 → H → ℂ :=
    ![column A (i,a), -column A (j,a), -column A (i,b), column A (j,b)]
  let v : Fin 4 → H → ℂ :=
    ![column B (j,b), column B (i,b), column B (j,a), column B (i,a)]
  have hu : ∀ x y, x ≠ y → star (u x) ⬝ᵥ u y = 0 := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;>
      simp [u,star_neg,neg_dotProduct,dotProduct_neg] at hxy ⊢ <;>
      apply col_orth ha <;> simp [hij,hab,Ne.symm hij,Ne.symm hab]
  have hv : ∀ x y, x ≠ y → star (v x) ⬝ᵥ v y = 0 := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;>
      simp [v] at hxy ⊢ <;> apply col_orth hb <;> simp [hij,hab,Ne.symm hij,Ne.symm hab]
  have hm : (∑ t, vecMulVec (u t) (v t)) = A * rectangle i j a b * Bᵀ := by
    simp [Fin.sum_univ_four, u, v, rectangle, Matrix.mul_add, Matrix.add_mul,
      single_term, Matrix.neg_vecMulVec, sub_eq_add_neg]
  have hl := orthogonal_bound u v hu hv (by
    rw [hm]
    exact h.supported_bound (copies_state (by decide : 2 ≤ 3) 2).1 he
      (rectangle_supported i j a b)) 0
  simp [Fin.sum_univ_four, u, v, sq_neg, sq_col] at hl
  linarith only [hl]

theorem diagonal_square (h : Run (Fin 2) (act A B (copies 3 2)) S)
    (he : S.trace.re * 2 = overlap S) (ha : Orthogonal A) (hb : Orthogonal B)
    {i j : Fin 3} (hs : ∀ z, weights B z ≠ 0 ↔ z.1 ≠ i ∧ z.2 ≠ j) :
    Plan (weights A) (weights B) :=
  (plan_iff_of_square (weights_nonneg A) (weights_nonneg B) hs).mpr (diagonal_balance h he ha hb)

end E17.Grid
