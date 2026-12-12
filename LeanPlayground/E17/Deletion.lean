module

public import LeanPlayground.E17.Basic

/-!
# Deleting a coordinate by two-way local measurements

Alice announces which of the d+1 coordinates she deleted. Bob tests for the
same subspace and reports success or failure. Both outputs have local
dimension d. On failure Bob writes the discarded coordinate to the first
basis state, so that the failed outcome is part of the complete instrument.
-/

@[expose] public noncomputable section
namespace E17

open Matrix

variable {d : ℕ}

/-- Bob tests membership in Alice's subspace. -/
def bob (i : Fin (d+1)) (j : Bool) : Matrix (Fin d) (Fin (d+1)) ℂ :=
  if j then Matrix.of fun x y => if i.succAbove x = y then 1 else 0
  else Matrix.of fun x y => if x.val = 0 ∧ i = y then 1 else 0

/-- Alice uses all single-coordinate deletions, with equal weight. -/
def alice (i : Fin (d+1)) : Matrix (Fin d) (Fin (d+1)) ℂ :=
  (Real.sqrt (d : ℝ))⁻¹ • bob i true

private theorem keep_gram (i x y : Fin (d+1)) :
    ((bob i true)ᴴ * bob i true) x y = if i = x then 0 else if x = y then 1 else 0 := by
  by_cases e : i = x
  · subst x
    simp [bob, Matrix.mul_apply, Fin.succAbove_ne]
  · obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm e)
    rw [Matrix.mul_apply, Finset.sum_eq_single t]
    · simp [bob, Fin.ne_succAbove]
    · intro j _ hj
      simp [bob, hj]
    · simp

private theorem drop_gram (hd : 2 ≤ d) (i x y : Fin (d+1)) :
    ((bob i false)ᴴ * bob i false) x y = if i = x then (if i = y then 1 else 0) else 0 := by
  let z : Fin d := ⟨0, by omega⟩
  have he (t : Fin d) : t.val = 0 ↔ t = z := by
    change t.val = z.val ↔ t = z
    rw [Fin.ext_iff]
  by_cases ex : i = x
  · subst x
    by_cases ey : i = y <;> simp [bob, Matrix.mul_apply, ey, he]
  · simp [bob, Matrix.mul_apply, ex]

theorem bob_complete (hd : 2 ≤ d) (i : Fin (d+1)) :
    ∑ j : Bool, (bob i j)ᴴ * bob i j = 1 := by
  rw [Fintype.sum_bool]
  ext x y
  rw [Matrix.add_apply, keep_gram, drop_gram hd]
  by_cases e : i = x
  · subst x
    simp [Matrix.one_apply]
  · simp [e, Matrix.one_apply]

private theorem inv_sqrt_sq (n : ℕ) :
    (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]

theorem alice_complete (hd : 2 ≤ d) : ∑ i : Fin (d+1), (alice i)ᴴ * alice i = 1 := by
  have h : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [alice, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, inv_sqrt_sq]
  ext x y
  rw [Matrix.sum_apply, Fin.sum_univ_succAbove _ x]
  simp [Matrix.smul_apply, Complex.real_smul, keep_gram, Fin.succAbove_ne, nsmul_eq_mul,
    Matrix.one_apply, h]

private theorem act_alice (i : Fin (d+1)) (j : Bool) (R : Bi (Fin (d+1))) :
    act (alice i) (bob i j) R = (d : ℝ)⁻¹ • act (bob i true) (bob i j) R := by
  simp only [act, alice, Matrix.kronecker, Matrix.smul_kronecker, Matrix.conjTranspose_smul, star_trivial,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_sqrt_sq]

private theorem keep_entry (i : Fin (d+1)) (R : Bi (Fin (d+1))) (x y : Fin d × Fin d) :
    act (bob i true) (bob i true) R x y =
      R (i.succAbove x.1, i.succAbove x.2) (i.succAbove y.1, i.succAbove y.2) := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,e⟩
  simp [act, Matrix.mul_apply, Fintype.sum_prod_type, bob,
    ite_mul, mul_ite, apply_ite (star : ℂ → ℂ)]

theorem deletion_success (hd : 2 ≤ d) (i : Fin (d+1)) :
    act (alice i) (bob i true) (rho (d+1)) = ((((d:ℝ)-1)/d)/(d+1)) • rho d := by
  have h : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h' : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))
  have h'' : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (show d+1 ≠ 0 by omega)
  rw [act_alice]
  ext x y
  rw [Matrix.smul_apply, keep_entry, Matrix.smul_apply]
  simp [rho, wedge, Complex.real_smul]
  field_simp

private theorem drop_entry (i : Fin (d+1)) (R : Bi (Fin (d+1))) (a b : Fin d) :
    act (bob i true) (bob i false) R (a,b) (a,b) =
      if b.val = 0 then R (i.succAbove a, i) (i.succAbove a, i) else 0 := by
  by_cases h : b.val = 0 <;>
    simp [act, Matrix.mul_apply, Fintype.sum_prod_type, bob, h, ite_mul, mul_ite,
      apply_ite (star : ℂ → ℂ)]

theorem deletion_failure (hd : 2 ≤ d) (i : Fin (d+1)) :
    (act (alice i) (bob i false) (rho (d+1))).trace.re = (1/(d:ℝ))/(d+1) := by
  let z : Fin d := ⟨0, by omega⟩
  have he (t : Fin d) : t.val = 0 ↔ t = z := by
    change t.val = z.val ↔ t = z
    rw [Fin.ext_iff]
  have h : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h' : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (show d+1 ≠ 0 by omega)
  have e : (act (alice i) (bob i false) (rho (d+1))).trace = ↑((1/(d:ℝ))/(d+1)) := by
    rw [act_alice, Matrix.trace_smul]
    simp [Matrix.trace, Fintype.sum_prod_type, drop_entry, he, rho, wedge, Fin.succAbove_ne,
      Complex.real_smul, nsmul_eq_mul]
    field_simp
  rw [e, Complex.ofReal_re]

end E17
