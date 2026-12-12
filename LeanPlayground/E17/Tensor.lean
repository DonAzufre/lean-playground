module

public import LeanPlayground.E17.Basic

/-! Regrouping registers, tensor products of positive operators and PPT bounds. -/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped ComplexOrder Kronecker

variable {H J K L : Type}

abbrev shuffle (H J : Type) := Equiv.prodProdProdComm H J H J

theorem par_eq (R : Bi H) (S : Bi J) :
    par R S = (R ⊗ₖ S).submatrix (shuffle H J) (shuffle H J) := rfl

theorem pt_par (R : Bi H) (S : Bi J) : pt (par R S) = par (pt R) (pt S) := rfl

theorem trace_par [Fintype H] [Fintype J] (R : Bi H) (S : Bi J) :
    (par R S).trace = R.trace * S.trace := by
  rw [← Matrix.trace_kronecker]
  exact (shuffle H J).sum_comp fun x => (R ⊗ₖ S) x x

theorem overlap_par [Fintype H] [Fintype J] {R : Bi H} (hr : R.IsHermitian) (S : Bi J) :
    overlap (par R S) = overlap R * overlap S := by
  have h : (∑ i : H, ∑ j : H, R (i,i) (j,j)).im = 0 := by
    apply Complex.conj_eq_iff_im.mp
    rw [← Complex.star_def, star_sum]
    simp_rw [star_sum, hr.apply]
    exact Finset.sum_comm
  have eqn : (∑ i : H × J, ∑ j : H × J, par R S (i,i) (j,j)) =
      (∑ i : H, ∑ j : H, R (i,i) (j,j)) * (∑ i : J, ∑ j : J, S (i,i) (j,j)) := by
    simp only [Fintype.sum_prod_type, par, Matrix.of_apply, Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  simp only [overlap, eqn, Complex.mul_re, h, zero_mul, sub_zero]

theorem act_par [Fintype H] [Fintype J] (A B : Matrix K H ℂ) (C D : Matrix L J ℂ)
    (R : Bi H) (S : Bi J) : act (Matrix.kronecker A C) (Matrix.kronecker B D) (par R S) = par (act A B R) (act C D S) := by
  have h : (A ⊗ₖ C) ⊗ₖ (B ⊗ₖ D) =
      ((A ⊗ₖ B) ⊗ₖ (C ⊗ₖ D)).submatrix (shuffle K L) (shuffle H J) := by
    ext x y
    change (A x.1.1 y.1.1 * C x.1.2 y.1.2) * (B x.2.1 y.2.1 * D x.2.2 y.2.2) =
      (A x.1.1 y.1.1 * B x.2.1 y.2.1) * (C x.1.2 y.1.2 * D x.2.2 y.2.2)
    ring
  unfold act Matrix.kronecker
  rw [h, par_eq R S, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]
  rfl


private theorem col_zero [Fintype H] {R : Matrix H H ℂ} (hr : R.PosSemidef)
    {i : H} (hi : R i i = 0) (j : H) : R j i = 0 := by
  classical
  have h : R *ᵥ (Pi.single i (1 : ℂ)) = 0 := by
    apply hr.dotProduct_mulVec_zero_iff.mp
    rw [Matrix.mulVec_single_one]
    simp [dotProduct, Pi.single_apply, hi]
  rw [Matrix.mulVec_single_one] at h
  exact congrFun h j

private theorem pivot [Fintype H] {R : Matrix H H ℂ} (hr : R.PosSemidef)
    (i : H) (hi : R i i ≠ 0) :
    (R - (R i i)⁻¹ • vecMulVec (R.col i) (star (R.col i))).PosSemidef := by
  classical
  let D : Matrix H H ℂ := Matrix.of fun x y => if y = i then R x i / R i i else 0
  let T := (R i i)⁻¹ • vecMulVec (R.col i) (star (R.col i))
  have hD : D * R = T := by
    ext x y
    simp [Matrix.mul_apply, D, T, vecMulVec, ite_mul, hr.isHermitian.apply, div_eq_mul_inv]
    ring
  have hT : T.IsHermitian := by
    ext x y
    simp [T, vecMulVec, hr.isHermitian.apply, star_mul', mul_comm]
  have hD' : R * Dᴴ = T := by
    rw [← hT.eq, ← hD, Matrix.conjTranspose_mul, hr.isHermitian.eq]
  have hDT : D * T = T := by
    ext x y
    simp [Matrix.mul_apply, D, T, vecMulVec, ite_mul, hr.isHermitian.apply]
    field_simp
  have h := hr.mul_mul_conjTranspose_same (1 - D)
  rw [Matrix.sub_mul, Matrix.one_mul, hD, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hD'] at h
  have hTD : T * Dᴴ = T := by
    calc
      _ = (D * R) * Dᴴ := by rw [hD]
      _ = _ := by rw [Matrix.mul_assoc, hD', hDT]
  rwa [hTD, sub_self, sub_zero] at h

private theorem row_kron_psd [Fintype J] {S : Matrix J J ℂ} (hs : S.PosSemidef)
    (w : H → ℂ) {s : ℂ} (h : 0 ≤ s) : ((s⁻¹ • vecMulVec w (star w)) ⊗ₖ S).PosSemidef := by
  classical
  have hi : 0 ≤ s⁻¹ := by
    obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp h
    rw [Complex.nonneg_iff, Complex.inv_re, Complex.inv_im, ← hi, neg_zero, zero_div]
    exact ⟨div_nonneg hr (Complex.normSq_nonneg _),rfl⟩
  let D : Matrix (H × J) J ℂ := Matrix.of fun a b => if a.2 = b then w a.1 else 0
  have he : (s⁻¹ • vecMulVec w (star w)) ⊗ₖ S = s⁻¹ • (D * S * Dᴴ) := by
    ext ⟨x,a⟩ ⟨y,b⟩
    change (s⁻¹ * (w x * star (w y))) * S a b = _
    simp [D, Matrix.mul_apply, ite_mul, mul_ite, apply_ite star]
    ring
  rw [he]
  exact (hs.mul_mul_conjTranspose_same D).smul hi

/-- A finite Schur complement argument for positivity of a tensor product.
At each nonzero pivot the removed rank-one term tensored with S is a congruence of S. -/
theorem kron_psd [Fintype H] [Fintype J] {R : Matrix H H ℂ} {S : Matrix J J ℂ}
    (hr : R.PosSemidef) (hs : S.PosSemidef) : (Matrix.kronecker R S).PosSemidef := by
  classical
  suffices ∀ t : Finset H, ∀ M : Matrix H H ℂ, M.PosSemidef → (∀ j ∉ t, M j j = 0) →
      (M ⊗ₖ S).PosSemidef from this .univ R hr (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro M hm h0
    have eq : M = 0 := by
      ext i j
      exact col_zero hm (h0 _ (by simp)) i
    rw [eq, Matrix.zero_kronecker]
    exact Matrix.PosSemidef.zero
  | @insert i t _ ih =>
    intro M hm ht
    by_cases h : M i i = 0
    · apply ih M hm
      intro j hj
      by_cases hji : j = i
      · exact hji ▸ h
      exact ht _ (by simp [hji, hj])
    let W := (M i i)⁻¹ • vecMulVec (M.col i) (star (M.col i))
    have hps : (M - W).PosSemidef := pivot hm i h
    have h0 : ∀ j ∉ t, (M - W) j j = 0 := by
      intro j hj
      by_cases hji : j = i
      · subst j
        simp [W, vecMulVec, hm.isHermitian.apply, h]
      have hjj := ht j (by simp [hji,hj])
      simp [W, vecMulVec, hm.isHermitian.apply, hjj, col_zero hm hjj i]
    have hw : (W ⊗ₖ S).PosSemidef := row_kron_psd hs (M.col i) hm.diag_nonneg
    have hsum := (ih (M - W) hps h0).add hw
    rwa [← Matrix.add_kronecker, sub_add_cancel] at hsum

theorem par_psd [Fintype H] [Fintype J] {R : Bi H} {S : Bi J}
    (hr : R.PosSemidef) (hs : S.PosSemidef) : (par R S).PosSemidef :=
  (kron_psd hr hs).submatrix (shuffle H J)

theorem par_cost [Fintype H] [Fintype J] {R : Bi H} {S : Bi J} {p q : ℝ}
    (hr : ∃ P N : Bi H, P.PosSemidef ∧ N.PosSemidef ∧ pt R = P - N ∧
      P.trace.re + N.trace.re = p)
    (hs : ∃ P N : Bi J, P.PosSemidef ∧ N.PosSemidef ∧ pt S = P - N ∧
      P.trace.re + N.trace.re = q) :
    ∃ P N : Bi (H × J), P.PosSemidef ∧ N.PosSemidef ∧ pt (par R S) = P - N ∧
      P.trace.re + N.trace.re = p*q := by
  obtain ⟨A,B,ha,hb,h₁,rfl⟩ := hr
  obtain ⟨C,D,hc,hd,h₂,rfl⟩ := hs
  refine ⟨par A C + par B D, par A D + par B C,
    (par_psd ha hc).add (par_psd hb hd), (par_psd ha hd).add (par_psd hb hc), ?_, ?_⟩
  · rw [pt_par, h₁, h₂]
    ext i j
    simp only [par, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply]
    ring
  · have a := (Complex.nonneg_iff.mp ha.trace_nonneg).2
    have b := (Complex.nonneg_iff.mp hb.trace_nonneg).2
    simp only [Matrix.trace_add, trace_par, Complex.add_re, Complex.mul_re, ← a, ← b]
    ring

end E17
