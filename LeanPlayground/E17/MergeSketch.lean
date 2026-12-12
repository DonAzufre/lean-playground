module

public import LeanPlayground.E17.MergeBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Random sign compression

All averages below are uniform finite sums. In a centered quadratic form
the diagonal terms vanish, and distinct ordered pairs of signs correlate
only for the two possible orders of the same pair.
-/

@[expose] public noncomputable section
namespace E17.Merge
open E17.Weak Matrix

variable {T C : Type} [Fintype T] [DecidableEq T] [Fintype C] [DecidableEq C]

private def turn (i : C) : (C → Bool) ≃ (C → Bool) where
  toFun s j := if i = j then !(s j) else s j
  invFun s j := if i = j then !(s j) else s j
  left_inv s := by funext j; by_cases h : i = j <;> simp [h]
  right_inv s := by funext j; by_cases h : i = j <;> simp [h]

private theorem four (i j k l : C) (hij : i ≠ j) :
    avg (fun s : C → Bool => (sgn (s i) * sgn (s j)) * (sgn (s k) * sgn (s l))) =
      (if i = k ∧ j = l then 1 else 0) + (if i = l ∧ j = k then 1 else 0) := by
  by_cases hik : i = k
  · subst k
    have e (s : C → Bool) :
        (sgn (s i) * sgn (s j)) * (sgn (s i) * sgn (s l)) = sgn (s j) * sgn (s l) := by
      rw [mul_mul_mul_comm, sgn_mul_self, one_mul]
    simp only [e, avg_sgn_mul, Ne.symm hij, and_false, ite_false, add_zero, true_and]
  by_cases hil : i = l
  · subst l
    have e (s : C → Bool) :
        (sgn (s i) * sgn (s j)) * (sgn (s k) * sgn (s i)) = sgn (s j) * sgn (s k) := by
      rw [mul_comm (sgn (s k)), mul_mul_mul_comm, sgn_mul_self, one_mul]
    simp [e, avg_sgn_mul, hik]
  simp only [hik, hil, false_and, ite_false, add_zero]
  apply avg_neg_eq_zero (turn i)
  intro s
  simp [turn, hij, hik, hil]

private abbrev Pair (T C : Type) := T × C × C

private def rev : Pair T C ≃ Pair T C :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)

private def pairSign (s : T × C → Bool) (x : Pair T C) : ℝ :=
  sgn (s (x.1,x.2.1)) * sgn (s (x.1,x.2.2))

private theorem paired (x y : Pair T C) (h : x.2.1 ≠ x.2.2) :
    avg (fun s => pairSign s x * pairSign s y) =
      (if x = y then 1 else 0) + (if rev x = y then 1 else 0) := by
  rcases x with ⟨t,i,j⟩
  rcases y with ⟨u,k,l⟩
  change i ≠ j at h
  unfold pairSign
  rw [four _ _ _ _ (by simpa using h)]
  by_cases e : t = u
  · subst u
    simp [rev, Prod.ext_iff, and_comm]
  simp [rev, Prod.ext_iff, e]

private def poly (a : Pair T C → ℝ) (s : T × C → Bool) : ℝ :=
  ∑ x, pairSign s x * a x

private theorem pair_poly (a : Pair T C → ℝ) (x : Pair T C) (h : x.2.1 ≠ x.2.2) :
    avg (fun s => pairSign s x * poly a s) = a x + a (rev x) := by
  simp only [poly, Finset.mul_sum, ← mul_assoc, avg_sum, avg_mul_const,
    paired x _ h, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Fintype.sum_ite_eq]

private theorem avg_poly_sq (a : Pair T C → ℝ) (ha : ∀ x, x.2.1 = x.2.2 → a x = 0) :
    avg (fun s => poly a s ^ 2) ≤ 2 * ∑ x, a x ^ 2 := by
  have e (s : T × C → Bool) : poly a s ^ 2 = ∑ x, (pairSign s x * poly a s) * a x := by
    rw [sq]
    conv_lhs => lhs; unfold poly
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => mul_right_comm _ _ _
  have ht : (∑ x, a (rev x) ^ 2) = ∑ x, a x ^ 2 :=
    Equiv.sum_comp rev (fun x => a x ^ 2)
  simp only [e, avg_sum, avg_mul_const]
  calc
    _ ≤ ∑ x, (a x ^ 2 + (a x ^ 2 + a (rev x) ^ 2) / 2) := by
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : x.2.1 = x.2.2
      · rw [ha _ hx, mul_zero]
        positivity
      rw [pair_poly a x hx]
      linarith only [sq_nonneg (a x - a (rev x))]
    _ = _ := by
      simp only [div_eq_mul_inv, Finset.sum_add_distrib, ← Finset.sum_mul, ht]
      ring

variable {K H J : Type} [Fintype K] [Nonempty K] [DecidableEq K]
  [Fintype H] [DecidableEq H] [Fintype J]

omit [Nonempty K] [DecidableEq K] [Fintype H] [DecidableEq H] in
private theorem gram (s : Signs K H) (i j : H) :
    ((sketch s)ᵀ * sketch s) i j =
      (Fintype.card K : ℝ)⁻¹ * ∑ k, sgn (s (k,i)) * sgn (s (k,j)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, sketch, Matrix.of_apply,
    div_mul_div_comm, Real.mul_self_sqrt (by positivity : (0:ℝ) ≤ Fintype.card K)]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_comm _ _

/-- The compressed Gram matrix is unbiased. -/
theorem sketch_mean (i j : H) :
    avg (fun s : Signs K H => ((sketch s)ᵀ * sketch s) i j) =
      if i = j then 1 else 0 := by
  have hn : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [gram, avg_const_mul, avg_sum, avg_sgn_mul, Prod.mk.injEq, true_and,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

/-- The expected squared norm is conserved for every input vector. -/
theorem sketch_energy (v : H → ℝ) :
    avg (fun s : Signs K H => energy (sketch s *ᵥ v)) = energy v := by
  have e (s : Signs K H) :
      energy (sketch s *ᵥ v) = v ⬝ᵥ (((sketch s)ᵀ * sketch s) *ᵥ v) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp only [energy, sq, dotProduct]
  simp only [e]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, avg_sum, avg_const_mul,
    avg_mul_const, sketch_mean, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Fintype.sum_ite_eq, energy, sq]

private def coeff (K : Type) (p v : H → ℝ) : Pair K H → ℝ :=
  fun x => if x.2.1 = x.2.2 then 0 else p x.2.1 * v x.2.2

omit [Nonempty K] [DecidableEq K] in
private theorem coeff_sq (p v : H → ℝ) :
    ∑ x, coeff K p v x ^ 2 ≤ (Fintype.card K : ℝ) * (energy p * energy v) := by
  calc
    _ ≤ ∑ x : Pair K H, (p x.2.1 * v x.2.2) ^ 2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      unfold coeff
      split
      · rw [zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _
      exact le_rfl
    _ = _ := by
      simp only [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, energy]
      exact mul_left_comm _ _ _

omit [DecidableEq K] [Fintype H] [DecidableEq H] in
private theorem gram_diag (s : Signs K H) (i : H) : ((sketch s)ᵀ * sketch s) i i = 1 := by
  have hn : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp [gram, hn]

omit [DecidableEq K] in
private theorem centered (s : Signs K H) (p v : H → ℝ) :
    p ⬝ᵥ (((sketch s)ᵀ * sketch s - 1) *ᵥ v) =
      (Fintype.card K : ℝ)⁻¹ * poly (coeff K p v) s := by
  simp only [poly, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j
    simp [gram_diag, coeff]
  simp only [h, ite_false, sub_zero, gram, coeff, pairSign, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem row_variance (p v : H → ℝ) :
    avg (fun s : Signs K H => (p ⬝ᵥ (((sketch s)ᵀ * sketch s - 1) *ᵥ v))^2) ≤
      2 * energy p / (Fintype.card K : ℝ) * energy v := by
  have hn : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have h := avg_poly_sq (coeff K p v) (by intro x hx; simp [coeff, hx])
  simp only [centered, mul_pow, avg_const_mul]
  refine (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left (coeff_sq (K := K) p v) (by positivity)))
    (sq_nonneg _)).trans_eq ?_
  field_simp

/-- Second moment of an arbitrary linear observer of the Gram error. -/
theorem sketch_variance (P : Matrix J H ℝ) (v : H → ℝ) :
    avg (fun s : Signs K H => energy (P *ᵥ (((sketch s)ᵀ * sketch s - 1) *ᵥ v))) ≤
      2 * mass P / (Fintype.card K : ℝ) * energy v := by
  change avg (fun s : Signs K H =>
    ∑ i, (P i ⬝ᵥ (((sketch s)ᵀ * sketch s - 1) *ᵥ v)) ^ 2) ≤ _
  rw [avg_sum]
  refine (Finset.sum_le_sum fun i _ => row_variance (K := K) (P i) v).trans_eq ?_
  simp only [mass, energy, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]

end E17.Merge
