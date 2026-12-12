module

public import LeanPlayground.E17.Basic

/-!
# A positive decomposition of the partial transpose

The unnormalised antisymmetric state is the identity minus swap. Transposing one
register turns swap into the rank-one operator on the unnormalised Bell vector.
Its line and orthogonal complement give the two signs of the partial transpose.
-/

@[expose] public noncomputable section

namespace E17

open scoped ComplexOrder Matrix

private lemma wedge_psd (d : ℕ) : (wedge d).PosSemidef := by
  have hw : wedge d = 1 - flipOp (Fin d) := by
    ext x y
    simp [wedge, flipOp, Matrix.one_apply, Prod.ext_iff]
  have hf : (flipOp (Fin d)).IsHermitian := by
    unfold Matrix.IsHermitian
    ext x y
    simp [Matrix.conjTranspose_apply, flipOp, and_comm, eq_comm]
  have hs : flipOp (Fin d) * flipOp (Fin d) = 1 := by
    ext x y
    have h (z : Fin d × Fin d) :
        flipOp (Fin d) x z = if x.swap = z then 1 else 0 := by
      simp [flipOp, Prod.ext_iff, and_comm]
    rw [Matrix.mul_apply]
    simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [flipOp, Matrix.one_apply, Prod.ext_iff, and_comm]
  have h : (wedge d)ᴴ * wedge d = (2 : ℂ) • wedge d := by
    rw [hw, (Matrix.isHermitian_one.sub hf).eq, sub_mul, one_mul, mul_sub,
      mul_one, hs, ← neg_sub 1 (flipOp (Fin d)), sub_neg_eq_add, two_smul]
  have hpos := Matrix.posSemidef_conjTranspose_mul_self (wedge d)
  rw [h] at hpos
  have hhalf : 0 ≤ (2 : ℂ)⁻¹ := inv_nonneg.mpr (by norm_num)
  simpa [smul_smul] using hpos.smul hhalf

private lemma norm_nonneg {d : ℕ} (hd : 2 ≤ d) :
    0 ≤ ((d : ℂ) * (d - 1 : ℂ))⁻¹ := by
  apply inv_nonneg.mpr
  apply mul_nonneg (Nat.cast_nonneg _)
  apply sub_nonneg.mpr
  exact_mod_cast (show 1 ≤ d by omega)

/-- The antisymmetric input is positive semidefinite. -/
theorem rho_psd {d : ℕ} (hd : 2 ≤ d) : (rho d).PosSemidef :=
  (wedge_psd d).smul (norm_nonneg hd)

private def omegaVec (d : ℕ) (x : Fin d × Fin d) : ℂ :=
  if x.1 = x.2 then 1 else 0

private def omegaProj (d : ℕ) : Bi (Fin d) :=
  (d : ℂ)⁻¹ • Matrix.vecMulVec (omegaVec d) (omegaVec d)

private lemma omega_dot (d : ℕ) : dotProduct (omegaVec d) (omegaVec d) = (d : ℂ) := by
  simp [dotProduct, Fintype.sum_prod_type, omegaVec]

private lemma omega_psd (d : ℕ) : (omegaProj d).PosSemidef := by
  have h : star (omegaVec d) = omegaVec d := by
    funext x
    simp [omegaVec]
  have hpos := Matrix.posSemidef_vecMulVec_self_star (omegaVec d)
  rw [h] at hpos
  exact hpos.smul (inv_nonneg.mpr <| Nat.cast_nonneg _)

private lemma omega_compl_psd {d : ℕ} (hd : (d : ℂ) ≠ 0) :
    (1 - omegaProj d).PosSemidef := by
  have hs : omegaProj d * omegaProj d = omegaProj d := by
    unfold omegaProj
    rw [smul_mul_assoc, mul_smul_comm, Matrix.vecMulVec_mul_vecMulVec, omega_dot,
      Matrix.vecMulVec_smul, inv_smul_smul₀ hd]
  have h := Matrix.posSemidef_conjTranspose_mul_self (1 - omegaProj d)
  rw [(Matrix.isHermitian_one.sub (omega_psd d).isHermitian).eq, sub_mul,
    one_mul, mul_sub, mul_one, hs, sub_self, sub_zero] at h
  exact h

private lemma pt_decomp {d : ℕ} (hd : (d : ℂ) ≠ 0) (hd' : (d : ℂ) - 1 ≠ 0) :
    pt (rho d) = ((d : ℂ) * (d - 1 : ℂ))⁻¹ • (1 - omegaProj d) -
      (d : ℂ)⁻¹ • omegaProj d := by
  have hw : pt (wedge d) = 1 - (d : ℂ) • omegaProj d := by
    rw [omegaProj, smul_inv_smul₀ hd]
    ext x y
    simp [pt, wedge, Matrix.one_apply, Prod.ext_iff, eq_comm,
      Matrix.vecMulVec_apply, omegaVec, and_comm, ← ite_and]
  change ((d : ℂ) * (d - 1 : ℂ))⁻¹ • pt (wedge d) = _
  rw [hw, smul_sub, smul_sub, sub_sub, smul_smul, ← add_smul]
  congr 2
  field_simp
  ring

/-- A positive-minus-positive certificate with total trace `1 + 2/d`. -/
theorem rho_cost {d : ℕ} (hd : 2 ≤ d) :
    ∃ P N : Bi (Fin d), P.PosSemidef ∧ N.PosSemidef ∧ pt (rho d) = P - N ∧
      P.trace.re + N.trace.re = 1 + 2 / (d : ℝ) := by
  have hn : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn' : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))
  refine ⟨_, _, (omega_compl_psd hn).smul (norm_nonneg hd),
    (omega_psd d).smul (inv_nonneg.mpr <| Nat.cast_nonneg d), pt_decomp hn hn', ?_⟩
  have ht : (omegaProj d).trace = 1 := by
    rw [omegaProj, Matrix.trace_smul, Matrix.trace_vecMulVec, omega_dot,
      smul_eq_mul, inv_mul_cancel₀ hn]
  have hp : ((d : ℂ) * (d - 1 : ℂ))⁻¹ * (d * (d : ℂ) - 1) = 1 + (d : ℂ)⁻¹ := by
    field_simp
    ring
  rw [Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub, ht, Matrix.trace_one,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, smul_eq_mul, smul_eq_mul,
    mul_one, hp, Complex.add_re, Complex.one_re, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, Complex.ofReal_re]
  ring

end E17
