module

public import LeanPlayground.E17.GridThin
public import LeanPlayground.E17.DoubleMixed

/-!
# Restriction of a perfect two-copy leaf to one wedge

Contract either input position against a vector a. If Alice annihilates
the entire slice at a, the four-term identity on the input support
reduces to the two-term identity on each complementary pair of slices.
No sparsity, orthogonality or normalization is assumed.
-/

@[expose] public noncomputable section
namespace E17.Grid
open Matrix

abbrev SymbolVec := Fin 3 → ℂ

def coord (t : Bool) (x y : Fin 3) : Site := if t then (x,y,()) else (y,x,())

def slice {H : Type} (t : Bool) (A : Matrix H Site ℂ) (a : SymbolVec) :
    Matrix H (Fin 3) ℂ :=
  Matrix.of fun i x => ∑ s, A i (coord t s x) * a s

theorem slice_mul {H J : Type} [Fintype H] (t : Bool) (L : Matrix J H ℂ)
    (A : Matrix H Site ℂ) (a : SymbolVec) :
    slice t (L * A) a = L * slice t A a := by
  ext i x
  simp only [slice, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

variable {A B : Matrix (Fin 2) Site ℂ}

private def delta (t : Bool) (A B : Matrix (Fin 2) Site ℂ)
    (i j : Fin 2) (a b x y : Fin 3) : ℂ :=
  A i (coord t a x) * B j (coord t b y) - A i (coord t a y) * B j (coord t b x) -
  A i (coord t b x) * B j (coord t a y) + A i (coord t b y) * B j (coord t a x)

private theorem bell_delta (h : loss (act A B (copies 3 2)) = 0) (t : Bool)
    (i j : Fin 2) (a b x y : Fin 3) :
    delta t A B i j a b x y = if i=j then delta t A B 0 0 a b x y else 0 := by
  have he (a b x y : Fin 3) :
      Double.Mixed (Double.row A i) (Double.row B j) a b x y =
      if i=j then Double.Mixed (Double.row A 0) (Double.row B 0) a b x y else 0 := by
    rw [Double.mixed_entry (by decide), Double.mixed_entry (by decide),
      kr_rows (copies_state (by decide : 2 ≤ 3) 2).1 (Matrix.kronecker A B)
        (sub_eq_zero.mp h) i j]
    split <;> simp
  cases t
  · have hh := he x y a b
    simp only [Double.Mixed, Double.row, Matrix.of_apply] at hh
    simp only [delta, coord, Bool.false_eq_true, ↓reduceIte]
    split_ifs at hh ⊢ <;> linear_combination hh
  · exact he a b x y

private def skew {H K : Type} (C : Matrix H (Fin 3) ℂ) (D : Matrix K (Fin 3) ℂ)
    (i : H) (j : K) (x y : Fin 3) : ℂ :=
  C i x * D j y - C i y * D j x

private theorem contracted (t : Bool) (a b : SymbolVec) (i j : Fin 2)
    (x y : Fin 3) (hz : slice t A b = 0) :
    skew (slice t A a) (slice t B b) i j x y =
    ∑ r, ∑ s, delta t A B i j r s x y * a r * b s := by
  have term (x y : Fin 3) :
      slice t A a i x * slice t B b j y - slice t A b i x * slice t B a j y =
      ∑ r, ∑ s, (A i (coord t r x) * B j (coord t s y) -
        A i (coord t s x) * B j (coord t r y)) * a r * b s := by
    rw [mul_comm (slice t A b i x)]
    simp only [slice, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [hz, Matrix.zero_apply, zero_mul, sub_zero] at term
  rw [skew, term, term]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by unfold delta; ring

private theorem evaluate {C D : Matrix (Fin 2) (Fin 3) ℂ}
    (i j : Fin 2) (u v : SymbolVec) :
    (C *ᵥ u) i * (D *ᵥ v) j - (C *ᵥ v) i * (D *ᵥ u) j =
      ∑ x, ∑ y, skew C D i j x y * u x * v y := by
  rw [mul_comm ((C *ᵥ v) i)]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by unfold skew; ring

theorem slice_leaf (h : loss (act A B (copies 3 2)) = 0)
    {t : Bool} {b : SymbolVec} (hz : slice t A b = 0) (a u v : SymbolVec) :
    ∃ c : ℂ, ∀ i j, (slice t A a *ᵥ u) i * (slice t B b *ᵥ v) j -
      (slice t A a *ᵥ v) i * (slice t B b *ᵥ u) j = if i=j then c else 0 := by
  refine ⟨∑ x, ∑ y, skew (slice t A a) (slice t B b) 0 0 x y * u x * v y, ?_⟩
  intro i j
  rw [evaluate]
  simp only [contracted _ _ _ _ _ _ _ hz]
  simp only [bell_delta h t i j]
  split <;> simp_all only [zero_mul, Finset.sum_const_zero]

end E17.Grid
