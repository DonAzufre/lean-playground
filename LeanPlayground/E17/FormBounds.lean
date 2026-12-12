module

public import LeanPlayground.E17.Forms
public import Mathlib.Tactic.Linarith

/-!
# Quadratic forms under local filters

The Bell vector is split into two test matrices. The first term is pulled
back through the local Kraus operators, and the residual is controlled by the
trace of the unnormalised output.
-/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped ComplexOrder

variable {H J : Type} [Fintype H] [Fintype J]

private def flat (M : Matrix H H ℂ) : H × H → ℂ := fun x => M x.1 x.2

private theorem form_flat (R : Bi H) (M : Matrix H H ℂ) :
    form R M = (star (flat M) ⬝ᵥ R *ᵥ flat M).re := by
  simp only [form, trace, diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, applyOp,
    Matrix.of_apply, flat, dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  exact congrArg Complex.re Finset.sum_comm

private theorem hs2_flat (M : Matrix H H ℂ) :
    hs2 M = (star (flat M) ⬝ᵥ flat M).re := by
  simp only [hs2, trace, diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    flat, dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  exact congrArg Complex.re Finset.sum_comm

theorem form_nonneg {R : Bi H} (h : R.PosSemidef) (M : Matrix H H ℂ) :
    0 ≤ form R M := by
  rw [form_flat]
  exact (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg _)).1

private theorem flat_cut (A B : Matrix J H ℂ) (Q : Matrix J J ℂ) :
    flat (cut A Q B) = (Matrix.kronecker A B)ᴴ *ᵥ flat Q := by
  funext x
  simp only [flat, cut, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    Fintype.sum_prod_type, Matrix.kronecker, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    star_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem form_act (A B : Matrix J H ℂ) (R : Bi H) (Q : Matrix J J ℂ) :
    form (act A B R) Q = form R (cut A Q B) := by
  rw [form_flat, form_flat, flat_cut, act, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

private theorem pair_bound {K : Type} [Fintype K] [DecidableEq K]
    {R : Matrix K K ℂ} (hr : R.PosSemidef) (v : K → ℂ) (i j : K) :
    (star (v i) * (R i j * v j)).re + (star (v j) * (R j i * v i)).re ≤
      (star (v i) * v i * R j j).re + (star (v j) * v j * R i i).re := by
  have h := (Complex.nonneg_iff.mp <| hr.dotProduct_mulVec_nonneg
    (Pi.single i (star (v j)) - Pi.single j (star (v i)))).1
  simp only [star_sub, Pi.star_single, star_star, Matrix.mulVec_sub,
    sub_dotProduct, dotProduct_sub, single_dotProduct, Matrix.mulVec, dotProduct_single] at h
  simp only [Complex.sub_re, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_im, Complex.conj_re] at h ⊢
  linarith

theorem form_le_hs2_trace {R : Bi H} (h : R.PosSemidef) (M : Matrix H H ℂ) :
    form R M ≤ hs2 M * R.trace.re := by
  classical
  let v := flat M
  let f (i j : H × H) := (star (v i) * (R i j * v j)).re
  let g (i j : H × H) := (star (v i) * v i * R j j).re
  have hsum : (∑ i, ∑ j, (f i j + f j i)) ≤ (∑ i, ∑ j, (g i j + g j i)) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pair_bound h v i j
  have fs : ∑ i, ∑ j, f j i = ∑ i, ∑ j, f i j := Finset.sum_comm
  have gs : ∑ i, ∑ j, g j i = ∑ i, ∑ j, g i j := Finset.sum_comm
  have hf : form R M = ∑ i, ∑ j, f i j := by
    simp only [form_flat, f, v, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum,
      Complex.re_sum]
  have hg : hs2 M * R.trace.re = ∑ i, ∑ j, g i j := by
    have him : R.trace.im = 0 := (Complex.nonneg_iff.mp h.trace_nonneg).2.symm
    rw [hs2_flat]
    have hc : (star v ⬝ᵥ v * R.trace).re = (star v ⬝ᵥ v).re * R.trace.re := by
      rw [Complex.mul_re, him, mul_zero, sub_zero]
    rw [← hc]
    simp only [g, trace, Matrix.diag_apply, dotProduct, Pi.star_apply, Finset.sum_mul,
      Finset.mul_sum, Complex.re_sum]
    exact Finset.sum_comm
  simp only [Finset.sum_add_distrib, fs, gs] at hsum
  rw [hf, hg]
  linarith

private theorem form_add_le {R : Bi H} (h : R.PosSemidef) (M N : Matrix H H ℂ) :
    form R (M + N) ≤ 2 * form R M + 2 * form R N := by
  have hd := form_nonneg h (M-N)
  have hs : flat (M-N) = flat M - flat N := rfl
  have ha : flat (M+N) = flat M + flat N := rfl
  simp only [form_flat, hs, ha, star_sub, star_add, Matrix.mulVec_add, Matrix.mulVec_sub,
    add_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_add,
    Complex.sub_re, Complex.add_re] at hd ⊢
  linarith

theorem overlap_cut [DecidableEq J] {R : Bi J} (h : R.PosSemidef) (Q : Matrix J J ℂ) :
    overlap R ≤ 2 * form R Q + 2 * hs2 (1 - Q) * R.trace.re := by
  have he : overlap R = form R 1 := by
    simp [form, overlap, applyOp, trace, Matrix.mulVec, dotProduct, Matrix.one_apply,
      Fintype.sum_prod_type, mul_ite]
  have hs := form_add_le h Q (1-Q)
  rw [add_sub_cancel] at hs
  rw [he]
  linarith only [hs, form_le_hs2_trace h (1-Q)]

end E17
