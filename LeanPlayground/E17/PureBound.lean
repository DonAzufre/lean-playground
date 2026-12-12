module

public import LeanPlayground.E17.ZeroTest
public import LeanPlayground.E17.Output
public import LeanPlayground.E17.Compression
public import LeanPlayground.E17.Cube

/-!
# A spectral constraint on pure inputs to exact Bell protocols

The squared largest Schmidt coefficient cannot exceed half the squared
norm of the input. At a measurement by Alice the quadratic forms of
the right Gram matrices add, while at a measurement by Bob the left
Gram matrices add. Cauchy–Schwarz relates the two formulations.
-/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped ComplexOrder Kronecker

variable {H J K I : Type}

/-- The possibly unnormalised pure state with coefficient matrix `M`. -/
def pureMatrix (M : Matrix H H ℂ) : Bi H :=
  vecMulVec (fun x => M x.1 x.2) (star (fun x => M x.1 x.2))

theorem pureMatrix_psd (M : Matrix H H ℂ) : (pureMatrix M).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

variable [Fintype H] [Fintype J] [Fintype K] [Fintype I]

omit [Fintype J] in
theorem act_pureMatrix (A B : Matrix J H ℂ) (M : Matrix H H ℂ) :
    act A B (pureMatrix M) = pureMatrix (A * M * Bᵀ) := by
  have h : (Matrix.kronecker A B) *ᵥ (fun x => M x.1 x.2) = fun y => (A * M * Bᵀ) y.1 y.2 := by
    funext y
    simp only [Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [pureMatrix, act, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, h]
  rfl

namespace PureBound

private theorem len_sum (v : H → ℂ) : sqLen v = ∑ i, ‖v i‖^2 := by
  simp [sqLen, dotProduct, Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow]

private theorem len_nonneg (v : H → ℂ) : 0 ≤ sqLen v :=
  (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg v)).1

private theorem cs (u v : H → ℂ) : (star u ⬝ᵥ v).re^2 ≤ sqLen u * sqLen v := by
  let col (w : H → ℂ) : Matrix H Unit ℂ := Matrix.of fun i _ => w i
  have he (a b : H → ℂ) : ((col a)ᴴ * col b).trace = star a ⬝ᵥ b := by
    simp [col, Matrix.trace, Matrix.mul_apply, dotProduct]
  simpa only [hs2, he, sqLen] using hs2_cs (col u) (col v)

private def Small (M : Matrix J H ℂ) : Prop :=
  ∀ v : H → ℂ, 2 * sqLen (M *ᵥ v) ≤ hs2 M * sqLen v

private theorem hs_adjoint (M : Matrix J H ℂ) : hs2 Mᴴ = hs2 M := by
  rw [hs2, hs2, Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

private theorem Small.adjoint {M : Matrix J H ℂ} (h : Small M) : Small Mᴴ := by
  intro v
  rw [hs_adjoint]
  by_cases hz : sqLen (Mᴴ *ᵥ v) = 0
  · rw [hz, mul_zero]
    exact mul_nonneg (hs2_nonneg _) (len_nonneg _)
  have hp := lt_of_le_of_ne (len_nonneg _) (Ne.symm hz)
  have hcs := cs v (M *ᵥ Mᴴ *ᵥ v)
  rw [dotProduct_mulVec (star v) M, ← Matrix.conjTranspose_conjTranspose M,
    ← Matrix.star_mulVec] at hcs
  simp only [Matrix.conjTranspose_conjTranspose] at hcs
  have hf := mul_le_mul_of_nonneg_left (h (Mᴴ *ᵥ v)) (len_nonneg v)
  apply le_of_mul_le_mul_right _ hp
  change (sqLen (Mᴴ *ᵥ v))^2 ≤ _ at hcs
  nlinarith only [hcs, hf]

private theorem sum_len [DecidableEq H] {A : I → Matrix J H ℂ} (ha : Complete A)
    (v : H → ℂ) : ∑ i, sqLen (A i *ᵥ v) = sqLen v := by
  unfold Complete at ha
  simp only [sqLen, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← Complex.re_sum, ← dotProduct_sum, ← Matrix.sum_mulVec, ha, Matrix.one_mulVec]

private theorem sum_hs [DecidableEq H] {A : I → Matrix J H ℂ} (ha : Complete A)
    (M : Matrix H K ℂ) : ∑ i, hs2 (A i * M) = hs2 M := by
  unfold Complete at ha
  have he (i : I) : (A i * M)ᴴ * (A i * M) = Mᴴ * ((A i)ᴴ * A i) * M := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [hs2, he, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul,
    ← Matrix.mul_sum, ha, Matrix.mul_one]

private theorem left [DecidableEq H] {A : I → Matrix J H ℂ} {M : Matrix H K ℂ}
    (ha : Complete A) (h : ∀ i, Small (A i * M)) : Small M := by
  intro v
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i v)
  simpa only [← Matrix.mulVec_mulVec, ← Finset.mul_sum, ← Finset.sum_mul, sum_len ha,
    sum_hs ha] using ht

private theorem right [DecidableEq H] {B : I → Matrix J H ℂ} {M : Matrix K H ℂ}
    (hb : Complete B) (h : ∀ i, Small (M * (B i)ᵀ)) : Small M := by
  have hh : Small Mᴴ := by
    apply left hb.conj
    intro i
    simpa only [Matrix.conjTranspose_mul, Matrix.transpose_conjTranspose] using (h i).adjoint
  simpa only [Matrix.conjTranspose_conjTranspose] using hh.adjoint

private theorem leaf {M : Matrix (Fin 2) (Fin 2) ℂ}
    (he : (pureMatrix M).trace.re * 2 = overlap (pureMatrix M)) : Small M := by
  obtain ⟨t,ht⟩ := bell_factor (pureMatrix_psd M) he
  have hoff (i j : Fin 2) (hn : i ≠ j) : M i j = 0 := by
    have h := ht i j i j
    simpa [pureMatrix, Matrix.vecMulVec_apply, hn] using h
  have hd (i : Fin 2) : ‖M i i‖^2 = t.re := by
    have h := congrArg Complex.re (ht i i i i)
    simpa [pureMatrix, Matrix.vecMulVec_apply, Complex.mul_conj', ← Complex.ofReal_pow] using h
  intro v
  simp [len_sum, hs2, Matrix.trace, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, hoff 0 1 (by decide), hoff 1 0 (by decide),
    Complex.conj_mul', ← Complex.ofReal_pow, mul_pow, hd]
  apply le_of_eq
  ring

private def loss (S : Bi (Fin 2)) : ℝ := S.trace.re * 2 - overlap S

private theorem loss_sum (S : I → Bi (Fin 2)) :
    loss (∑ i, S i) = ∑ i, loss (S i) := by
  have he : overlap (∑ i, S i) = ∑ i, overlap (S i) := by
    unfold overlap
    simp only [Matrix.sum_apply, ← Complex.re_sum]
    congr 1
    exact Finset.sum_comm_cycle
  simp only [loss, Matrix.trace_sum, Complex.re_sum, he, Finset.sum_sub_distrib, Finset.sum_mul]

private theorem all_zero {f : I → ℝ} (hn : ∀ i, 0 ≤ f i) (he : ∑ i, f i = 0) (i : I) :
    f i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp he i (Finset.mem_univ _)

private theorem small_of_run [DecidableEq H] {R : Bi H} {S : Bi (Fin 2)}
    (h : Run (Fin 2) R S) (he : loss S = 0) {M : Matrix H H ℂ}
    (hm : R = pureMatrix M) : Small M := by
  induction h with
  | done R e =>
    have hc := (complete_single (relabel e)).mpr (relabel_complete e)
    rw [hm, act_pureMatrix] at he
    exact left hc fun _ => right hc fun _ => leaf (sub_eq_zero.mp he)
  | @round H J I L _ _ _ _ _ _ R A B T ha hb next ih =>
    have hn (i : I) (j : L) : 0 ≤ loss (T i j) := by
      have hp := pureMatrix_psd M
      rw [← hm] at hp
      have hps := (next i j).psd (hp.mul_mul_conjTranspose_same (Matrix.kronecker (A i) (B i j)))
      apply sub_nonneg.mpr
      simpa only [Fintype.card_fin, Nat.cast_ofNat, mul_comm] using (overlap_bounds hps).2
    simp only [loss_sum] at he
    have hz (i : I) : ∑ j, loss (T i j) = 0 :=
      all_zero (fun i => Finset.sum_nonneg fun j _ => hn i j) he i
    apply left ha
    intro i
    apply right (hb i)
    intro j
    exact ih i j (all_zero (hn i) (hz i) j) (by rw [hm, act_pureMatrix])

end PureBound
open PureBound

variable [DecidableEq H] {M : Matrix H H ℂ} {S : Bi (Fin 2)}

/-- Exact Bell output forces a pointwise bound on the right Gram form. -/
theorem Run.pure_bound (h : Run (Fin 2) (pureMatrix M) S) (he : S.trace.re * 2 = overlap S)
    (v : H → ℂ) : 2 * (∑ i, ‖(M *ᵥ v) i‖^2) ≤ hs2 M * (∑ i, ‖v i‖^2) := by
  simpa only [len_sum] using small_of_run h (sub_eq_zero.mpr he) rfl v

/-- The same estimate on the left Gram form. -/
theorem Run.pure_bound_adjoint (h : Run (Fin 2) (pureMatrix M) S)
    (he : S.trace.re * 2 = overlap S) (v : H → ℂ) :
    2 * (∑ i, ‖(Mᴴ *ᵥ v) i‖^2) ≤ hs2 M * (∑ i, ‖v i‖^2) := by
  simpa only [len_sum, hs_adjoint] using (small_of_run h (sub_eq_zero.mpr he) rfl).adjoint v

end E17
