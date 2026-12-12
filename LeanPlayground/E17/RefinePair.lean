module

public import LeanPlayground.E17.RefineCode
public import LeanPlayground.E17.Gram.Swap

/-!
# Reading the swap endpoint as a two-register test

Registers zero and two carry the exchange operator. The remaining two
registers contribute only the square of the input's squared norm.
-/

@[expose] public noncomputable section
namespace E17.Refine
open Matrix
open scoped ComplexOrder

private def endpoint : QOp Qut :=
  (2 : ℝ) • (((9999 : ℝ) / 10000) • (1 : QOp Qut) +
    ((1 : ℝ) / 10000) • FourCert.swap02)

private theorem local_pair (x y : Bool → Qut) (i j k l : Qut) :
    endpoint (x false, i, x true, j) (y false, k, y true, l) =
      if i = k ∧ j = l then 2 * pairOp x y else 0 := by
  have e : x = y ↔ x false = y false ∧ x true = y true := by
    simp [funext_iff, Bool.forall_bool]
  have f : (fun b => x (!b)) = y ↔ x false = y true ∧ x true = y false := by
    simp [funext_iff, Bool.forall_bool, and_comm]
  by_cases h : i = k <;> by_cases h' : j = l <;>
    simp [endpoint, Matrix.one_apply, FourCert.swap02, pairOp, e, f, h, h',
      Complex.real_smul, Complex.ofReal_div, mul_add]

private theorem power_pair {n : ℕ} (x y : Bool → word 3 n) (i j k l : word 3 n) :
    fourPow endpoint n (x false, i, x true, j) (y false, k, y true, l) =
      if i = k ∧ j = l then (2:ℂ)^n * ampl pairOp n x y else 0 := by
  induction n with
  | zero =>
    change Unit at i j k l
    change Bool → Unit at x y
    change (1 : QOp Unit) (x false, i, x true, j) (y false, k, y true, l) =
      if i = k ∧ j = l then (2:ℂ)^0 * 1 else 0
    simp
  | succ n ih =>
    change Qut × word 3 n at i j k l
    change Bool → Qut × word 3 n at x y
    have he := local_pair (fun b => (x b).1) (fun b => (y b).1) i.1 j.1 k.1 l.1
    have ht := ih (fun b => (x b).2) (fun b => (y b).2) i.2 j.2 k.2 l.2
    change endpoint ((x false).1, i.1, (x true).1, j.1)
      ((y false).1, k.1, (y true).1, l.1) *
      fourPow endpoint n ((x false).2, i.2, (x true).2, j.2)
        ((y false).2, k.2, (y true).2, l.2) =
      if i = k ∧ j = l then (2:ℂ)^(n+1) *
        (pairOp (fun b => (x b).1) (fun b => (y b).1) *
          ampl pairOp n (fun b => (x b).2) (fun b => (y b).2)) else 0
    simp only [he, ht, Prod.ext_iff, ite_mul, mul_ite,
      zero_mul, mul_zero, ← ite_and, and_assoc, and_comm, and_left_comm]
    split <;> ring

private def pack (H : Type) : ((Bool → H) × H × H) ≃ Four H where
  toFun p := (p.1 false, p.2.1, p.1 true, p.2.2)
  invFun q := (fun b => if b then q.2.2.1 else q.1, q.2.1, q.2.2.2)
  left_inv p := by
    refine Prod.ext ?_ rfl
    funext b
    cases b <;> rfl
  right_inv _ := rfl

private theorem sum_four {H : Type} [Fintype H] (f : Four H → ℂ) :
    ∑ x, f x = ∑ x : Bool → H, ∑ i, ∑ j, f (x false, i, x true, j) := by
  rw [← (pack H).sum_comp f, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

private theorem quad_pair {H : Type} (v : H → ℂ) (x : Bool → H) (i j : H) :
    quadVec v (x false, i, x true, j) = repVec v x * v i * v j := by
  rw [quadVec, repVec, Fintype.prod_bool]
  ring

private theorem pair_action {n : ℕ} (v : word 3 n → ℂ) (x : Bool → word 3 n)
    (i j : word 3 n) :
    (fourPow endpoint n *ᵥ quadVec v) (x false, i, x true, j) =
      (2:ℂ)^n * (ampl pairOp n *ᵥ repVec v) x * v i * v j := by
  rw [Matrix.mulVec, dotProduct, sum_four]
  simp only [power_pair, quad_pair, ite_mul, zero_mul, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Fintype.sum_ite_eq, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

private theorem pair_expectation {n : ℕ} (v : word 3 n → ℂ) :
    (star (quadVec v) ⬝ᵥ (fourPow endpoint n *ᵥ quadVec v)).re =
      (2:ℝ)^n * test pairOp v * (sqLen v)^2 := by
  have he : star (quadVec v) ⬝ᵥ (fourPow endpoint n *ᵥ quadVec v) =
      (2:ℂ)^n * (star (repVec v) ⬝ᵥ (ampl pairOp n *ᵥ repVec v)) * (star v ⬝ᵥ v)^2 := by
    rw [dotProduct, sum_four]
    simp only [Pi.star_apply, pair_action, quad_pair, star_mul, dotProduct, sq,
      Finset.sum_mul, Finset.mul_sum]
    conv_rhs =>
      arg 2; ext _; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have er : (sqLen v : ℂ) = star v ⬝ᵥ v := by
    refine Complex.ext rfl ?_
    exact (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).2
  rw [he, ← er, ← Complex.ofReal_pow, Complex.re_mul_ofReal, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rfl

private theorem raw_bound {n : ℕ} (v : word 3 n → ℂ) :
    (8:ℝ)^n * eighth (code (basis3 n) v) ≤
      test pairOp v * ((2:ℝ)^n)^4 * (sqLen v)^2 := by
  have h := FourCert.chain_swap n v
  rw [fourPow_K, ← quad_trace] at h
  change _ ≤ (star (quadVec v) ⬝ᵥ (fourPow endpoint n *ᵥ quadVec v)).re at h
  rw [pair_expectation] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (8:ℝ)^n)).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← pow_mul, mul_comm n 4, pow_mul]
  ring

theorem pair_bound {n : ℕ} (v : word 3 n → ℂ) (hv : sqLen v = 1) :
    (8:ℝ)^n * eighth (code (basis3 n) v) ≤ test pairOp v * (hs2 (code (basis3 n) v))^4 := by
  refine (raw_bound v).trans_eq ?_
  rw [code_length, hv, one_pow, mul_one, mul_one]

private theorem test_scale {n : ℕ} (v : word 3 n → ℂ) (a : ℝ) :
    test pairOp (a • v) = (a^2)^2 * test pairOp v := by
  have hs : (repVec (a • v) : (Bool → word 3 n) → ℂ) = (a^2) • repVec v := by
    funext x
    simp only [repVec, Fintype.prod_bool, Pi.smul_apply, Complex.real_smul, Complex.ofReal_pow]
    ring
  rw [test, hs, Matrix.mulVec_smul, star_smul, star_trivial, smul_dotProduct, dotProduct_smul,
    smul_smul, Complex.smul_re, smul_eq_mul, ← sq]
  rfl

private theorem length_scale {n : ℕ} (v : word 3 n → ℂ) (a : ℝ) :
    sqLen (a • v) = a^2 * sqLen v := by
  rw [sqLen, star_smul, star_trivial, smul_dotProduct, dotProduct_smul, smul_smul,
    Complex.smul_re, smul_eq_mul, ← sq]
  rfl

private theorem small_scale {n : ℕ} {v : word 3 n → ℂ} (hs : small v) (a : ℝ) :
    small (a • v) := by
  intro u hu
  rw [length_scale, dotProduct_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    mul_left_comm ((17/18:ℝ)^n)]
  exact mul_le_mul_of_nonneg_left (hs u hu) (sq_nonneg _)

theorem extend_bound {n : ℕ} (c : ℝ) (hc : 0 ≤ c)
    (ht : ∀ v : word 3 n → ℂ, sqLen v = 1 → small v → test pairOp v ≤ c)
    (v : word 3 n → ℂ) (hs : small v) :
    (8:ℝ)^n * eighth (code (basis3 n) v) ≤ c * (hs2 (code (basis3 n) v))^4 := by
  apply le_trans (raw_bound v)
  have hv : 0 ≤ sqLen v := (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).1
  rcases hv.eq_or_lt with he | hp
  · rw [← he, zero_pow (by decide), mul_zero]
    exact mul_nonneg hc (by positivity)
  let a := (Real.sqrt (sqLen v))⁻¹
  have ha : a^2 = (sqLen v)⁻¹ := by unfold a; rw [inv_pow, Real.sq_sqrt hp.le]
  have hn : sqLen (a • v) = 1 := by rw [length_scale, ha, inv_mul_cancel₀ hp.ne']
  have hb := ht (a • v) hn (small_scale hs a)
  rw [test_scale, ha, inv_pow, inv_mul_le_iff₀ (by positivity)] at hb
  rw [code_length, mul_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity))
    (sq_nonneg _)).trans_eq ?_
  ring

end E17.Refine
