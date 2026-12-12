module

public import LeanPlayground.E17.RefineCode
public import LeanPlayground.E17.StrongCut
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# Product overlaps of the projected cut

A product of unit qutrit vectors encodes a contraction in the skew basis.
This controls every product coefficient of a projected cut without a
spectral decomposition of the cut.
-/

@[expose] public noncomputable section
namespace E17.Refine
open Matrix
open scoped ComplexOrder

private theorem local_project (x i j : Qut) :
    (∑ a : Qut, ∑ b : Qut, rho 3 (i,j) (a,b) * eps x a b) =
      (3:ℂ)⁻¹ * eps x i j := by
  have hs : eps x j i = -eps x i j := by
    fin_cases x <;> fin_cases i <;> fin_cases j <;> simp [eps]
  simp only [rho, wedge, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_sub, sub_mul,
    Finset.sum_sub_distrib, mul_ite, ite_mul, zero_mul, mul_one, mul_zero]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq]
  rw [hs]
  ring

private theorem basis_project {n : ℕ} (x i j : word 3 n) :
    (∑ a, ∑ b, copies 3 n (i,j) (a,b) * basis3 n x a b) =
      ((3:ℂ)^n)⁻¹ * basis3 n x i j := by
  induction n with
  | zero =>
    change Unit at i j x
    change (∑ a : Unit, ∑ b : Unit, (1 : Bi Unit) (i,j) (a,b) * (1 : Op Unit) a b) =
      ((3:ℂ)^0)⁻¹ * (1 : Op Unit) i j
    simp
  | succ n ih =>
    change Qut × word 3 n at i j x
    have h := congrArg₂ (· * ·) (local_project x.1 i.1 j.1) (ih x.2 i.2 j.2)
    rw [mul_mul_mul_comm] at h
    change (∑ a : Qut × word 3 n, ∑ b : Qut × word 3 n,
      (par (rho 3) (copies 3 n)) (i,j) (a,b) * Matrix.kronecker (eps x.1) (basis3 n x.2) a b) =
      ((3:ℂ)^(n+1))⁻¹ * Matrix.kronecker (eps x.1) (basis3 n x.2) i j
    simp only [par, Matrix.of_apply, Matrix.kronecker, kroneckerMap_apply,
      Fintype.sum_prod_type, pow_succ', mul_inv]
    rw [← h, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => ?_
    ring

private theorem code_project {n : ℕ} (u : word 3 n → ℂ) :
    applyOp (copies 3 n) (code (basis3 n) u) =
      ((3:ℂ)^n)⁻¹ • code (basis3 n) u := by
  ext i j
  simp only [applyOp, of_apply, Matrix.mulVec, dotProduct, code,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, mul_left_comm, ← basis_project]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

private theorem tr_flat {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    (Aᴴ * B).trace = star (fun i : H × H => A i.1 i.2) ⬝ᵥ (fun i => B i.1 i.2) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  exact Finset.sum_comm

private theorem tr_apply {n : ℕ} (X Z : Op (word 3 n)) :
    ((applyOp (copies 3 n) X)ᴴ * Z).trace = (Xᴴ * applyOp (copies 3 n) Z).trace := by
  rw [tr_flat, tr_flat]
  simp only [applyOp, of_apply]
  change star (copies 3 n *ᵥ (fun i => X i.1 i.2)) ⬝ᵥ _ =
    star (fun i : word 3 n × word 3 n => X i.1 i.2) ⬝ᵥ copies 3 n *ᵥ (fun i => Z i.1 i.2)
  rw [star_mulVec, (copies_state (d := 3) (by decide) n).1.isHermitian.eq,
    ← dotProduct_mulVec]

private theorem tr_pair {n : ℕ} (u v : word 3 n → ℂ) (Z : Op (word 3 n))
    (he : applyOp (copies 3 n) Z = code (basis3 n) v) :
    ((code (basis3 n) u)ᴴ * Z).trace = (6:ℂ)^n * (star u ⬝ᵥ v) := by
  have h := tr_apply (code (basis3 n) u) Z
  rw [he, code_project, tr_code, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul] at h
  simp only [star_inv₀, star_pow, star_ofNat] at h
  rw [show (6:ℂ) = 3 * 2 by norm_num, mul_pow, mul_assoc, ← h]
  field_simp

private theorem unit_gram (u : Qut → ℂ) (hu : sqLen u = 1) :
    (1 - code eps u * (code eps u)ᴴ).PosSemidef := by
  have h : (1:ℂ) = star u ⬝ᵥ u := by
    refine Complex.ext hu.symm ?_
    exact (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg u)).2
  have e : 1 - code eps u * (code eps u)ᴴ = vecMulVec (star u) u := by
    ext i j
    rw [Matrix.sub_apply, Matrix.one_apply, h]
    fin_cases i <;> fin_cases j <;>
      simp [code, Matrix.mul_apply, Fin.sum_univ_three, eps, vecMulVec, dotProduct] <;> ring
  rw [e]
  exact Matrix.posSemidef_vecMulVec_star_self _

private theorem tensor_contract {H J : Type} [Fintype H] [Fintype J]
    [DecidableEq H] [DecidableEq J] {A : Op H} {B : Op J}
    (hA : (1 - A * Aᴴ).PosSemidef) (hB : (1 - B * Bᴴ).PosSemidef) :
    (1 - Matrix.kronecker A B * (Matrix.kronecker A B)ᴴ).PosSemidef := by
  have ht := (kron_psd hA (Matrix.PosSemidef.one (n := J))).add
    (kron_psd (Matrix.posSemidef_self_mul_conjTranspose A) hB)
  have he : 1 - Matrix.kronecker A B * (Matrix.kronecker A B)ᴴ =
      Matrix.kronecker (1 - A * Aᴴ) (1 : Op J) + Matrix.kronecker (A * Aᴴ) (1 - B * Bᴴ) := by
    simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    conv_lhs => lhs; rw [← Matrix.one_kronecker_one]
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
    ring
  exact he.symm ▸ ht

private theorem unit_contract : (1 - (1 : Op Unit) * (1 : Op Unit)ᴴ).PosSemidef := by
  simp [Matrix.PosSemidef.zero]

private theorem product_contract {n : ℕ} (u : Fin n → Qut → ℂ) (hu : ∀ i, sqLen (u i) = 1) :
    (1 - code (basis3 n) (pure u) * (code (basis3 n) (pure u))ᴴ).PosSemidef := by
  induction n with
  | zero =>
    have e : code (basis3 0) (pure u) = (1 : Op Unit) := by
      change (∑ i : Unit, pure u i • (1 : Op Unit)) = _
      simp [pure]
    rw [e]
    exact unit_contract
  | succ n ih =>
    let v := fun i : Fin n => u i.succ
    have e : code (basis3 (n+1)) (pure u) =
        Matrix.kronecker (code eps (u 0)) (code (basis3 n) (pure v)) := by
      change (∑ x : Qut × word 3 n, pure u x • Matrix.kronecker (eps x.1)
        (basis3 n x.2)) = _
      ext ⟨a,i⟩ ⟨b,j⟩
      simp only [Fintype.sum_prod_type, code, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.kronecker, Matrix.kroneckerMap_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [pure, Fin.prod_univ_succ, Merge.letters, Fin.cases_zero, Fin.cases_succ, v]
      ring
    rw [e]
    exact tensor_contract (unit_gram _ (hu 0)) (ih v fun i => hu i.succ)

private theorem hs2_contract {H J : Type} [Fintype H] [Fintype J] [DecidableEq H]
    (A : Matrix J H ℂ) (M : Op H) (hM : (1 - M * Mᴴ).PosSemidef) :
    hs2 (A * M) ≤ hs2 A := by
  have h := (Complex.nonneg_iff.mp (hM.mul_mul_conjTranspose_same A).trace_nonneg).1
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at h
  rw [hs2, hs2, Matrix.trace_mul_comm _ (A * M), Matrix.trace_mul_comm _ A,
    Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc] at h ⊢
  exact sub_nonneg.mp h

private theorem cut_norm_sq {H J : Type} [Fintype H] [Fintype J] [DecidableEq H]
    (A B : Matrix J H ℂ) (Q : Op J) (hQ : Qᴴ = Q) (hqa : hs2 (Q*A) ≤ hs2 A)
    (M : Op H) (hM : (1 - M * Mᴴ).PosSemidef) :
    ‖(Mᴴ * cut A Q B).trace‖^2 ≤ hs2 A * hs2 B := by
  let z := ((cut A Q B)ᴴ * M).trace
  have hz : ‖(Mᴴ * cut A Q B).trace‖ = ‖z‖ := by
    have e := Matrix.trace_conjTranspose ((cut A Q B)ᴴ * M)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at e
    rw [e, norm_star]
  rw [hz]
  by_cases h0 : z = 0
  · simp [h0]; exact mul_nonneg (hs2_nonneg A) (hs2_nonneg B)
  have h := cut_sq A B Q (star z • M) hQ
  have e : z * star z = ((‖z‖^2:ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm (star z), e,
    Complex.ofReal_re, Matrix.mul_smul] at h
  have scale (N : Matrix J H ℂ) : hs2 (star z • N) = ‖z‖^2 * hs2 N := by
    rw [hs2, hs2, Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, e, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [scale, mul_left_comm, sq (‖z‖^2)] at h
  have hh := le_of_mul_le_mul_left h (by positivity)
  exact hh.trans ((mul_le_mul_of_nonneg_left
    ((hs2_contract _ _ hM).trans hqa) (hs2_nonneg B)).trans_eq (mul_comm _ _))

/-- A cut exceeding the auxiliary threshold can only have exponentially
small normalized overlap with every product vector. -/
theorem overlap_small {n : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (A B : Matrix J (word 3 n) ℂ) (Q : Matrix J J ℂ)
    (hQ : Qᴴ = Q) (hqa : hs2 (Q*A) ≤ hs2 A) (v : word 3 n → ℂ)
    (he : applyOp (copies 3 n) (cut A Q B) = code (basis3 n) v)
    (hf : ((27/17:ℝ)^n / ((3:ℝ)^n)^2) * (hs2 A * hs2 B) <
      form (copies 3 n) (cut A Q B)) : small v := by
  intro u hu
  have h := cut_norm_sq A B Q hQ hqa _ (product_contract u hu)
  rw [tr_pair _ _ _ he, norm_mul, norm_pow, Complex.norm_ofNat, mul_pow] at h
  rw [← hs2_apply_copies, he, code_length] at hf
  have ht := (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ (27/17:ℝ)^n / ((3:ℝ)^n)^2)).trans hf.le
  have swap (x : ℝ) : (x^n)^2 = (x^2)^n := by rw [← pow_mul, mul_comm n 2, pow_mul]
  rw [← mul_assoc, swap 3, swap 6, ← div_pow, ← mul_pow, ← mul_assoc, ← mul_pow] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (27/17 / (3:ℝ)^2 * 6^2)^n)
  rw [← mul_assoc, ← mul_pow]
  norm_num at ht ⊢
  exact ht

end E17.Refine
