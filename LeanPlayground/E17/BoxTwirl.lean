module

public import LeanPlayground.E17.Signs

/-!
# A finite local twirl preserving the antisymmetric input

A cyclic shift and independent column signs give the required matrix
element identity on one register. Independent choices on every site
preserve every copy under the common action of the two parties.
-/

@[expose] public noncomputable section
namespace E17.Box
open Matrix
open scoped Kronecker

variable {H J I T : Type} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
  [Fintype I] [Fintype T]

private def Moment (U : I → Matrix H H ℂ) : Prop :=
  ∀ p q a b : H, (∑ i, star (U i p a) * U i q b) =
    if p = q ∧ a = b then (Fintype.card I : ℂ) / (Fintype.card H : ℂ) else 0

private theorem Moment.tensor {U : I → Matrix H H ℂ} {V : T → Matrix J J ℂ}
    (hu : Moment U) (hv : Moment V) :
    Moment (fun i : I × T => U i.1 ⊗ₖ V i.2) := by
  unfold Moment at hu hv
  rintro ⟨p,g⟩ ⟨q,h⟩ ⟨a,x⟩ ⟨b,y⟩
  have he (i : I) (t : T) :
      star ((U i ⊗ₖ V t) (p,g) (a,x)) * (U i ⊗ₖ V t) (q,h) (b,y) =
      (star (U i p a) * U i q b) * (star (V t g x) * V t h y) := by
    rw [Matrix.kronecker_apply, Matrix.kronecker_apply, star_mul', mul_mul_mul_comm]
  simp only [Fintype.sum_prod_type, he, ← Finset.mul_sum, ← Finset.sum_mul, hu, hv,
    Fintype.card_prod, Nat.cast_mul, ← div_mul_div_comm]
  simp [← ite_and, and_assoc, and_comm, and_left_comm]

private theorem Moment.sum {U : I → Matrix H H ℂ} (hu : Moment U) (X : Matrix H H ℂ) :
    (∑ i, (U i)ᴴ * X * U i) =
      ((Fintype.card I:ℂ) * X.trace / (Fintype.card H:ℂ)) • 1 := by
  ext a b
  unfold Moment at hu
  have he : (∑ i, (U i)ᴴ * X * U i) a b =
      ∑ q, ∑ p, (∑ i, star (U i p a) * U i q b) * X p q := by
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
  rw [he, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases hab : a = b
  · simp only [hu, hab, and_true, ite_mul, zero_mul, Fintype.sum_ite_eq', ↓reduceIte,
      mul_one, ← Finset.mul_sum, Matrix.trace, Matrix.diag_apply]
    ring
  · simp only [hu, hab, and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero, mul_zero]

private theorem rho_invariant {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (hu : Uᴴ * U = 1) :
    act U U (rho d) = rho d := by
  have hw : wedge d = 1 - flipOp (Fin d) := by
    ext
    simp [wedge, flipOp, Matrix.one_apply, Prod.ext_iff]
  have hf : (U ⊗ₖ U) * flipOp (Fin d) = flipOp (Fin d) * (U ⊗ₖ U) := by
    ext x y
    have hr (z : Fin d × Fin d) : flipOp (Fin d) z y = if z = y.swap then 1 else 0 := by
      simp [flipOp, Prod.ext_iff]
    have hl (z : Fin d × Fin d) : flipOp (Fin d) x z = if x.swap = z then 1 else 0 := by
      simp [flipOp, Prod.ext_iff, and_comm]
    simp [Matrix.mul_apply, hr, hl, Matrix.kroneckerMap_apply, mul_comm]
  have hc : (U ⊗ₖ U) * (U ⊗ₖ U)ᴴ = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      mul_eq_one_comm.mp hu, Matrix.one_kronecker_one]
  unfold act Matrix.kronecker
  rw [rho, hw, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.mul_one, hf,
    Matrix.sub_mul, Matrix.mul_assoc, hc, Matrix.mul_one]

private abbrev Local (d : ℕ) := Fin d × (Fin d → Bool)

private def signedShift {d : ℕ} [NeZero d] (i : Local d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun p a => if p = a + i.1 then (Weak.sgn (i.2 a) : ℂ) else 0

private theorem shift_unit {d : ℕ} [NeZero d] (i : Local d) :
    (signedShift i)ᴴ * signedShift i = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, signedShift, Matrix.of_apply,
    apply_ite (star : ℂ → ℂ), star_zero, ite_mul, zero_mul, Fintype.sum_ite_eq',
    add_right_cancel_iff, Matrix.one_apply]
  by_cases h : a = b <;> simp [h, ← Complex.ofReal_mul]

private theorem shift_moment (d : ℕ) [NeZero d] : Moment (@signedShift d _) := by
  intro p q a b
  have hsign : (∑ s : Fin d → Bool, (Weak.sgn (s a) : ℂ) * (Weak.sgn (s b) : ℂ)) =
      if a = b then (Fintype.card (Fin d → Bool) : ℂ) else 0 := by
    have h := congrArg Complex.ofReal (Weak.sum_sigma_mul (some a) (some b))
    simpa [Weak.sigma, apply_ite Complex.ofReal] using h
  have hs (t : Fin d) : (∑ s : Fin d → Bool,
      star (signedShift (t,s) p a) * signedShift (t,s) q b) =
      if p = a+t ∧ q = b+t ∧ a = b then (Fintype.card (Fin d → Bool) : ℂ) else 0 := by
    by_cases hp : p = a+t <;> by_cases hq : q = b+t <;>
      simp [signedShift, hp, hq, hsign]
  rw [Fintype.sum_prod_type, show Fintype.card (Local d) = _ from Fintype.card_prod _ _]
  simp only [hs]
  by_cases h : a = b
  · subst b
    have ht := Equiv.sum_comp (Equiv.addLeft a)
      (fun t => if p = t ∧ q = t ∧ a = a then (Fintype.card (Fin d → Bool) : ℂ) else 0)
    rw [show (∑ t : Fin d, if p = a+t ∧ q = a+t ∧ a = a then
      (Fintype.card (Fin d → Bool) : ℂ) else 0) = _ from ht]
    have hd : (Fintype.card (Fin d) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    rw [Nat.cast_mul, mul_div_cancel_left₀ _ hd]
    simp [ite_and, eq_comm]
  · simp [h]

private theorem family (d n : ℕ) [NeZero d] :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
      (U : I → Matrix (word d n) (word d n) ℂ),
      (∀ i, (U i)ᴴ * U i = 1) ∧ (∀ i, act (U i) (U i) (copies d n) = copies d n) ∧
      Moment U := by
  induction n with
  | zero =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ => 1, ?_, ?_, ?_⟩
    · simp
    · simp [act, Matrix.kronecker]
    · change Moment (fun _ : Unit => (1 : Matrix Unit Unit ℂ))
      rintro ⟨⟩ ⟨⟩ ⟨⟩ ⟨⟩
      simp
  | succ n ih =>
    obtain ⟨I, iI, nI, U, hu, ha, hm⟩ := ih
    refine ⟨Local d × I, inferInstance, inferInstance,
      fun i => signedShift i.1 ⊗ₖ U i.2, ?_, ?_, (shift_moment d).tensor hm⟩
    · intro i
      change (signedShift i.1 ⊗ₖ U i.2)ᴴ * (signedShift i.1 ⊗ₖ U i.2) = 1
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, shift_unit, hu,
        Matrix.one_kronecker_one]
    · intro i
      change act (Matrix.kronecker (signedShift i.1) (U i.2))
        (Matrix.kronecker (signedShift i.1) (U i.2)) (par (rho d) (copies d n)) = _
      rw [act_par, rho_invariant _ (shift_unit _), ha]
      rfl

/-- A finite family of local unitaries preserving the joint input whose
uniform conjugation average on a single party is completely depolarising. -/
theorem twirl (d n : ℕ) (hd : 2 ≤ d) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
      (U : I → Matrix (word d n) (word d n) ℂ),
      (∀ i, (U i)ᴴ * U i = 1) ∧ (∀ i, act (U i) (U i) (copies d n) = copies d n) ∧
      ∀ X : Matrix (word d n) (word d n) ℂ, (∑ i, (U i)ᴴ * X * U i) =
        ((Fintype.card I:ℂ) * X.trace / (d:ℂ)^n) • 1 := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨I, iI, nI, U, hu, ha, hm⟩ := family d n
  refine ⟨I, iI, nI, U, hu, ha, fun X => ?_⟩
  simpa only [word_card, Nat.cast_pow] using hm.sum X

end E17.Box
