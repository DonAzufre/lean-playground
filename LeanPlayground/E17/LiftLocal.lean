module

public import LeanPlayground.E17.LiftDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Steering on one letter in arbitrary dimension

Fix Bob's symbol y. On the other d symbols the centered coordinate
functions sum to zero, and their covariance has one missing direction.
The first sign supplies this constant direction, and the second sign
supplies the column indexed by y.
-/

@[expose] public noncomputable section
namespace E17.Weak.Lift

variable {d : ℕ}

def u (k x : Fin (d+1)) : ℝ := if k = x then 1 else -1

theorem u_unit (k x : Fin (d+1)) : u k x * u k x = 1 := by
  unfold u
  split <;> norm_num

def center (k j : Fin (d+1)) : ℝ := 1 - if j = k then (d : ℝ) else 0

def D (g : Pick d) (k y : Fin (d+1)) : ℝ :=
  if g.1 = y then 0
  else if k = y then sgn g.2.2
  else (center k g.1 + sgn g.2.1) / Real.sqrt d

theorem D_off (g : Pick d) (k : Fin (d+1)) : D g k g.1 = 0 := by
  simp [D]

private theorem skip_sum (y : Fin (d+1)) (f : Fin (d+1) → ℝ) :
    (∑ j, if j = y then 0 else f j) = ∑ j, f j - f y := by
  have h (j : Fin (d+1)) : (if j = y then 0 else f j) =
      f j - (if j = y then f y else 0) := by
    by_cases he : j = y <;> simp [he]
  simp only [h, Finset.sum_sub_distrib, Fintype.sum_ite_eq']

private theorem center_sum (k : Fin (d+1)) : ∑ j, center k j = 1 := by
  simp [center, Finset.sum_sub_distrib]

private theorem center_product (k l : Fin (d+1)) :
    ∑ j, center k j * center l j = 1 - d * center l k := by
  have h (j : Fin (d+1)) : center k j * center l j =
      center l j - (if j = k then (d:ℝ) * center l k else 0) := by
    by_cases he : j = k <;> simp [he, center]
    ring
  simp only [h, Finset.sum_sub_distrib, Fintype.sum_ite_eq', center_sum]

theorem D_sum (_hd : 2 ≤ d) (k y : Fin (d+1)) : ∑ g, D g k y = 0 := by
  rw [Fintype.sum_prod_type]
  by_cases hk : k = y
  · apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = y <;>
      norm_num [Fintype.sum_prod_type, Fintype.sum_bool, D, hj, hk, sgn]
  have h (j : Fin (d+1)) : (∑ t : Bool × Bool, D (j,t) k y) =
      if j = y then 0 else 4 * center k j / Real.sqrt d := by
    by_cases hj : j = y <;>
      norm_num [Fintype.sum_prod_type, Fintype.sum_bool, D, hj, hk, sgn]
    ring
  simp only [h, skip_sum, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, center_sum]
  simp [center, Ne.symm hk]

private theorem ordinary (hd : 2 ≤ d) (k l y : Fin (d+1)) (hk : k ≠ y) (hl : l ≠ y) :
    (∑ g, D g k y * D g l y) = if k = l then 4 * (d : ℝ) else 0 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h (j : Fin (d+1)) : (∑ t : Bool × Bool, D (j,t) k y * D (j,t) l y) =
      if j = y then 0 else (4 / d : ℝ) * (center k j * center l j + 1) := by
    by_cases hj : j = y
    · simp [D, hj]
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, D, hj, hk, hl, sgn, div_mul_div_comm,
      Real.mul_self_sqrt hd'.le]
    ring
  rw [Fintype.sum_prod_type]
  simp only [h, skip_sum, ← Finset.mul_sum, Finset.sum_add_distrib, center_product,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]
  by_cases hkl : k = l <;>
    simp only [center, ite_eq_right (Ne.symm hk), ite_eq_right (Ne.symm hl), hkl, ite_true, ite_false] <;>
    field_simp <;> ring

theorem D_orth (hd : 2 ≤ d) (k l y : Fin (d+1)) :
    ∑ g, D g k y * D g l y = if k = l then 4 * (d : ℝ) else 0 := by
  rw [Fintype.sum_prod_type]
  by_cases hk : k = y <;> by_cases hl : l = y
  · have h (j : Fin (d+1)) : (∑ t : Bool × Bool, D (j,t) k y * D (j,t) l y) =
        if j = y then 0 else 4 := by
      by_cases hj : j = y <;>
        norm_num [Fintype.sum_prod_type, Fintype.sum_bool, D, hj, hk, hl]
    simp only [h, skip_sum]
    simp [hk, hl]
    ring
  · rw [ite_eq_right (hk ▸ Ne.symm hl)]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = y <;>
      norm_num [Fintype.sum_prod_type, Fintype.sum_bool, D, hj, hk, hl, sgn]
  · rw [ite_eq_right (hl ▸ hk)]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : j = y <;>
      norm_num [Fintype.sum_prod_type, Fintype.sum_bool, D, hj, hk, hl, sgn]
  · simpa only [Fintype.sum_prod_type] using ordinary hd k l y hk hl

private theorem D_row (g : Pick d) (y : Fin (d+1)) (hy : g.1 ≠ y) :
    ∑ k, D g k y = sgn g.2.2 + d * sgn g.2.1 / Real.sqrt d := by
  have h (k : Fin (d+1)) : D g k y = (if k = y then sgn g.2.2 else 0) +
      (if k = y then 0 else (center g.1 k + sgn g.2.1) / Real.sqrt d) := by
    by_cases hk : k = y <;> simp [D, hk, hy, center, eq_comm]
  simp only [h, Finset.sum_add_distrib, Fintype.sum_ite_eq', skip_sum, div_eq_mul_inv, ← Finset.sum_mul,
    center_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  simp only [center, ite_eq_right (Ne.symm hy)]
  ring

theorem D_dot (_hd : 2 ≤ d) (g : Pick d) (x y : Fin (d+1)) (hx : x ≠ y) (hy : g.1 ≠ y) :
    ∑ k, u k x * D g k y = val d (decide (g.1 = x)) g.2 := by
  have h (k : Fin (d+1)) : u k x * D g k y =
      (if k = x then 2 * D g x y else 0) - D g k y := by
    by_cases he : k = x <;> simp [he, u]
    ring
  simp only [h, Finset.sum_sub_distrib, Fintype.sum_ite_eq', D_row g y hy]
  by_cases he : g.1 = x <;> simp [D, hx, hy, val, center, he] <;> ring

end E17.Weak.Lift
