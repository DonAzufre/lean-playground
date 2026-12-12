module

public import LeanPlayground.E17.GridAxes
public import LeanPlayground.E17.GridDiagonal
public import LeanPlayground.E17.CommonFilter

/-!
# Exact square nodes in arbitrary product coordinates

The original nine input columns are indexed by two qutrit labels and a
trivial register. Dropping that last label identifies a common input
filter with congruence by a Kronecker product on the grid.
-/
@[expose] public noncomputable section
namespace E17.Grid
open Matrix
open scoped Kronecker

variable {H : Type} [Fintype H] {A B : Matrix H Site ℂ} {p q : W}

def effect (A : Matrix H Site ℂ) : Matrix G G ℂ := (Aᴴ * A).submatrix site site

private def labels : G ≃ Site :=
  ⟨site,fun x => (x.1,x.2.1),fun _ => rfl,fun ⟨_,_,⟨⟩⟩ => rfl⟩

theorem effect_frame (U V : SymbolMatrix) (A : Matrix H Site ℂ) :
    effect (A * commonFilter 3 2 ![U,V]) = (U ⊗ₖ V)ᴴ * effect A * (U ⊗ₖ V) := by
  let P := commonFilter 3 2 ![U,V]
  have he : P.submatrix labels labels = U ⊗ₖ V := by
    ext ⟨i,a⟩ ⟨j,b⟩
    change U i j * (V a b * (1 : Matrix Unit Unit ℂ) () ()) = U i j * V a b
    rw [Matrix.one_apply_eq, mul_one]
  change ((A * P)ᴴ * (A * P)).submatrix labels labels =
    (U ⊗ₖ V)ᴴ * (Aᴴ * A).submatrix labels labels * (U ⊗ₖ V)
  rw [← he, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem effect_diag (h : effect A = form p) : Orthogonal A ∧ weights A = p := by
  constructor
  · intro x y hxy
    change effect A x y = 0
    rw [h,form, Matrix.diagonal_apply_ne _ hxy]
  · funext x
    change (effect A x x).re = p x
    rw [h,form,Matrix.diagonal_apply_eq,Complex.ofReal_re]

variable [DecidableEq H] {S : Bi (Fin 2)} {U V : SymbolMatrix}

theorem frame_balance (h : Run (Fin 2) (act A B (copies 3 2)) S)
    (he : S.trace.re * 2 = overlap S)
    (ha : (U ⊗ₖ V)ᴴ * effect A * (U ⊗ₖ V) = form p)
    (hb : (U ⊗ₖ V)ᴴ * effect B * (U ⊗ₖ V) = form q) :
    0 ≤ p ∧ 0 ≤ q ∧ Balanced p q := by
  obtain ⟨T,ht,ht'⟩ := h.common (by decide) he ![U,V]
  obtain ⟨hp,rfl⟩ := effect_diag ((effect_frame _ _ _).trans ha)
  obtain ⟨hq,rfl⟩ := effect_diag ((effect_frame _ _ _).trans hb)
  exact ⟨weights_nonneg _,weights_nonneg _,diagonal_balance ht ht' hp hq⟩

/-- Even a singular common filter is allowed. -/
theorem frame_square (h : Run (Fin 2) (act A B (copies 3 2)) S)
    (he : S.trace.re * 2 = overlap S)
    (ha : (U ⊗ₖ V)ᴴ * effect A * (U ⊗ₖ V) = form p)
    (hb : (U ⊗ₖ V)ᴴ * effect B * (U ⊗ₖ V) = form q)
    {i j : Fin 3} (hs : ∀ z, q z ≠ 0 ↔ z.1 ≠ i ∧ z.2 ≠ j) :
    Plan p q := by
  obtain ⟨hp,hq,hh⟩ := frame_balance h he ha hb
  exact (plan_iff_of_square hp hq hs).mpr hh

end E17.Grid
