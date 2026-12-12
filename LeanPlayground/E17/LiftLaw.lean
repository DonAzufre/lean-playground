module

public import LeanPlayground.E17.LiftDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected number of retained pairs after coherent deletion

Before multiplication by the squared amplitude, the records have a product
distribution. A single coordinate contributes a centered random variable of
second moment d+1. Integrating over all but one coordinate gives the
marginal probability of keeping that pair.
-/

@[expose] public noncomputable section
namespace E17.Weak.Lift

variable {d n : ℕ}

theorem prob_nonneg (hd : 2 ≤ d) (z : Samples d n) : 0 ≤ prob z := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h (b : Bool) : 0 ≤ mult d b := by unfold mult; split <;> linarith
  have hp : 0 ≤ factors d z.2 := Finset.prod_nonneg fun i _ =>
    div_nonneg (h _) (by positivity)
  unfold prob
  positivity

private def offset (d : ℕ) (b : Bool) : ℝ :=
  2 * (1 - (d:ℝ) * (if b then 1 else 0))

private def secondMoment (d : ℕ) (b : Bool) : ℝ :=
  1 + ((offset d b)^2 + (2-(d:ℝ))^2) / d

private theorem four_signs (A B C u v r : ℝ) :
    (∑ t : Bool × Bool, ((A+B*((u+v*sgn t.1)/r-sgn t.2))^2+C)) =
      4*(A^2 + 2*A*B*(u/r) + B^2*(1 + (u^2+v^2)/r^2) + C) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, sgn, Bool.false_eq_true,
    ↓reduceIte]
  ring

private def base (d : ℕ) (b : Bool) : ℝ :=
  (4*(d:ℝ))⁻¹ * (mult d b / ((d:ℝ)+1))

private theorem one_site (d : ℕ) (b : Bool) (A B C : ℝ) :
    (∑ p : Pick d, base d b * ((A+B*val d b p.2)^2+C)) =
      mult d b / d * (A^2 + 2*A*B*(offset d b / Real.sqrt d) +
        B^2 * secondMoment d b + C) := by
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
  unfold val
  rw [four_signs, Real.sq_sqrt (by positivity)]
  unfold offset secondMoment base
  unfold offset
  push_cast
  have hp : (d:ℝ)+1 ≠ 0 := by positivity
  field_simp

private theorem mixed_moment (hd : 2 ≤ d) (A B C : ℝ) :
    (∑ b, mult d b / d * (A^2 + 2*A*B*(offset d b / Real.sqrt d) +
      B^2 * secondMoment d b + C)) =
      A^2 + B^2*((d:ℝ)+1) + C := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hr := Real.sqrt_pos_of_pos hp
  simp only [Fintype.sum_bool, secondMoment, offset, mult, Bool.false_eq_true, ↓reduceIte]
  field_simp
  ring

private def shifted (A B : ℝ) (z : Samples d n) : ℝ :=
  ((4*(d:ℝ))^n)⁻¹ * factors d z.2 *
    (A + B * ∑ i, val d (z.2 i) (z.1 i).2)^2

private def splitAt (d : ℕ) (i : Fin (n+1)) :
    (Bool × Pick d) × Samples d n ≃ Samples d (n+1) where
  toFun w := (i.insertNth w.1.2 w.2.1, i.insertNth w.1.1 w.2.2)
  invFun z := ((z.2 i, z.1 i), (fun j => z.1 (i.succAbove j), fun j => z.2 (i.succAbove j)))
  left_inv w := by simp
  right_inv z := by apply Prod.ext <;> simp [Fin.insertNth_eq_iff] <;> rfl

private theorem shifted_split (A B : ℝ) (i : Fin (n+1)) (b : Bool) (p : Pick d)
    (z : Samples d n) :
    shifted A B (splitAt d i ((b,p),z)) =
      base d b * shifted (A+B*val d b p.2) B z := by
  unfold shifted factors base
  rw [Fin.prod_univ_succAbove _ i, Fin.sum_univ_succAbove _ i, pow_succ]
  simp only [splitAt, Equiv.coe_fn_mk, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
    mul_inv_rev]
  ring

private theorem marginal (A B : ℝ) (i : Fin (n+1)) (f : Bool → ℝ)
    (ih : ∀ a, (∑ z : Samples d n, shifted a B z) =
      a^2 + (n:ℝ)*((d:ℝ)+1)*B^2) :
    (∑ z : Samples d (n+1), shifted A B z * f (z.2 i)) =
      ∑ b, mult d b / d * (A^2 + 2*A*B*(offset d b / Real.sqrt d) +
        B^2 * secondMoment d b + (n:ℝ)*((d:ℝ)+1)*B^2) * f b := by
  rw [← (splitAt d i).sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  have hh (p : Pick d) (z : Samples d n) : (splitAt d i ((b,p),z)).2 i = b := by
    simp [splitAt]
  simp only [shifted_split, hh, ← Finset.sum_mul, ← Finset.mul_sum, ih]
  rw [← one_site]
  simp only [← Finset.mul_sum]

private theorem shifted_mass (hd : 2 ≤ d) (n : ℕ) (A B : ℝ) :
    (∑ z : Samples d n, shifted A B z) = A^2 + (n:ℝ)*((d:ℝ)+1)*B^2 := by
  induction n generalizing A with
  | zero => simp [shifted, factors]
  | succ n ih =>
    have h := marginal A B (0 : Fin (n+1)) (fun _ => 1) ih
    simp only [mul_one] at h
    rw [h, mixed_moment hd]
    push_cast
    ring

theorem prob_mass (hd : 2 ≤ d) (n : ℕ) [NeZero n] :
    ∑ z : Samples d n, prob z = 1 := by
  change (∑ z : Samples d n, shifted a0 (a (Fin n × Fin (d+1))) z) = _
  rw [shifted_mass hd]
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one] using a_norm (Fin n × Fin (d+1))

private def scale (d n : ℕ) := a (Fin n × Fin (d+1))

private theorem scale_norm (d n : ℕ) [NeZero n] :
    a0^2 + (n:ℝ)*((d:ℝ)+1)*(scale d n)^2 = 1 := by
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, scale] using a_norm (Fin n × Fin (d+1))

private theorem prob_hit (hd : 2 ≤ d) (i : Fin n) :
    (∑ z : Samples d n, prob z * (if z.2 i then (0:ℝ) else 1)) =
      fraction d * (1 + 4*a0*scale d n / Real.sqrt d -
        ((d:ℝ)+1) * (scale d n)^2 + (scale d n)^2 * secondMoment d false) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let B := scale d (n+1)
    change (∑ z : Samples d (n+1), shifted a0 B z * (if z.2 i then (0:ℝ) else 1)) = _
    rw [marginal a0 B i (fun b => if b then 0 else 1) (fun a => shifted_mass hd n a B)]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add,
      mul_one, offset, sub_zero, mult, fraction]
    congr 1
    have h := scale_norm d (n+1)
    rw [Nat.cast_succ] at h
    unfold B
    linear_combination h

private theorem scale_identity (d n : ℕ) :
    (n:ℝ) * (2 * a0 * scale d n) = Real.sqrt n / Real.sqrt ((d:ℝ)+1) := by
  have h : 0 ≤ (n:ℝ) * (2 * a0 * scale d n) := by
    unfold a0 scale a
    positivity
  rw [← Real.sqrt_sq h, ← Real.sqrt_div (by positivity)]
  congr 1
  simp only [scale, mul_pow, a0_sq, a_sq, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  by_cases hn : (n:ℝ) = 0
  · simp [hn]
  field_simp

private theorem linear_gain (hd : 2 ≤ d) (n : ℕ) :
    Real.sqrt n / ((d:ℝ)+1) ≤
      (n:ℝ) * fraction d * (4*a0*scale d n / Real.sqrt d) := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ) := by linarith
  have hf : 1 ≤ 2 * fraction d := by
    rw [fraction, ← mul_div_assoc, le_div_iff₀ hp]
    linarith
  have ht := Real.sqrt_pos_of_pos hp
  have hv : Real.sqrt ((d:ℝ)+1) * Real.sqrt d ≤ (d:ℝ)+1 := by
    calc
      _ ≤ Real.sqrt ((d:ℝ)+1) * Real.sqrt ((d:ℝ)+1) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (by positivity)
  calc
    _ ≤ Real.sqrt n / (Real.sqrt ((d:ℝ)+1) * Real.sqrt d) :=
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hv
    _ ≤ 2 * fraction d * (Real.sqrt n / (Real.sqrt ((d:ℝ)+1) * Real.sqrt d)) :=
      le_mul_of_one_le_left (by positivity) hf
    _ = _ := by rw [← div_div, ← scale_identity]; ring

/-- The positive contribution grows as the square root of the block size.
Discarding the on-site quadratic term costs at most one in the expected count. -/
theorem prob_gain (hd : 2 ≤ d) (n : ℕ) [NeZero n] :
    (n:ℝ) * fraction d + Real.sqrt n / ((d:ℝ)+1) - 1 ≤
      ∑ z : Samples d n, prob z * (out z : ℝ) := by
  simp only [out, hits, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [prob_hit hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnorm := scale_norm d n
  rw [a0_sq] at hnorm
  have hv : 0 ≤ secondMoment d false := by unfold secondMoment; positivity
  obtain ⟨hp, hq⟩ := fraction_bounds hd
  have hq' : (n:ℝ) * fraction d * (((d:ℝ)+1) * (scale d n)^2) ≤ 1 := by
    rw [show (n:ℝ) * fraction d * (((d:ℝ)+1) * (scale d n)^2) =
      fraction d * ((n:ℝ)*((d:ℝ)+1)*(scale d n)^2) by ring]
    exact (mul_le_of_le_one_right hp.le (by linarith)).trans hq
  have hr : 0 ≤ (n:ℝ) * fraction d * ((scale d n)^2 * secondMoment d false) := by positivity
  linarith only [hr, hq', linear_gain hd n]

end E17.Weak.Lift
