module

public import LeanPlayground.E17.Basic

/-!
# Discarding and reindexing local registers

Reading a basis label of the first register and retaining the second is a
complete local instrument. On a tensor product, every pair of outcomes
leaves the second state unchanged up to the probability of the outcome.
-/

@[expose] public noncomputable section
namespace E17

open Matrix

private theorem select_act {H J : Type} [Fintype H] [DecidableEq H]
    (A B : Matrix J H ℂ) (f g : J → H)
    (ha : ∀ x y, A x y = if f x = y then 1 else 0)
    (hb : ∀ x y, B x y = if g x = y then 1 else 0)
    (R : Bi H) (x y : J × J) :
    act A B R x y = R (f x.1, g x.2) (f y.1, g y.2) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  simp [act, Matrix.mul_apply, Matrix.kronecker,
    Fintype.sum_prod_type, ha, hb, ite_mul, mul_ite, apply_ite (star : ℂ → ℂ)]

/-- Measure the first register in the computational basis and retain the second. -/
def dropLeft {H : Type} (J : Type) [DecidableEq H] [DecidableEq J] (i : H) :
    Matrix J (H × J) ℂ :=
  Matrix.of fun k u => if (i,k) = u then 1 else 0

theorem drop_complete (H J : Type) [Fintype H] [Fintype J] [DecidableEq H] [DecidableEq J] :
    ∑ i : H, (dropLeft J i)ᴴ * dropLeft J i = 1 := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dropLeft, Matrix.of_apply]
  rw [← Fintype.sum_prod_type (fun u : H × J =>
    star (if u = x then (1 : ℂ) else 0) * (if u = y then 1 else 0))]
  simp [apply_ite (star : ℂ → ℂ), Matrix.one_apply, eq_comm]

theorem drop_act {H J : Type} [Fintype H] [Fintype J] [DecidableEq H] [DecidableEq J]
    (R : Bi H) (S : Bi J) (i j : H) :
    act (dropLeft J i) (dropLeft J j) (par R S) = R (i,j) (i,j) • S := by
  ext x y
  rw [select_act (dropLeft J i) (dropLeft J j) (Prod.mk i) (Prod.mk j) (fun _ _ => rfl) (fun _ _ => rfl)]
  rfl

/-- The local permutation matrix for an equivalence of register indices. -/
def relabel {H J : Type} [DecidableEq J] (e : H ≃ J) : Matrix J H ℂ :=
  Matrix.of fun i j => if i = e j then 1 else 0

theorem relabel_complete {H J : Type} [DecidableEq H] [DecidableEq J] [Fintype J]
    (e : H ≃ J) : (relabel e)ᴴ * relabel e = 1 := by
  ext i j
  simp [Matrix.mul_apply, relabel, apply_ite (star : ℂ → ℂ), Matrix.one_apply, eq_comm]

theorem relabel_act {H J : Type} [Fintype H] [DecidableEq J]
    (e : H ≃ J) (R : Bi H) (x y : J × J) :
    act (relabel e) (relabel e) R x y =
      R (e.symm x.1, e.symm x.2) (e.symm y.1, e.symm y.2) := by
  classical
  have h (i : J) (j : H) : relabel e i j = if e.symm i = j then 1 else 0 := by
    simp [relabel, Equiv.symm_apply_eq]
  exact select_act _ _ e.symm e.symm h h R x y

end E17
