module

public import LeanPlayground.E17.Sparse

/-! Independent coordinates give a distribution of coherent lists on a word. -/

@[expose] public noncomputable section
namespace E17

variable {H J O : Type} [DecidableEq H] [DecidableEq J]
  {R : Bi H} {T : Bi J} {c r b s : ℝ}

private theorem pair_event (A : Sampler O R c r) (B : Sampler O T b s)
    (i j : O) (u v : H × J) :
    (∑ l : A.I × B.I, if (A.x l.1 i, B.x l.2 i) = u ∧
        (A.y l.1 j, B.y l.2 j) = v then A.w l.1 * B.w l.2 else 0) =
      (∑ l, if A.x l i = u.1 ∧ A.y l j = v.1 then A.w l else 0) *
      (∑ l, if B.x l i = u.2 ∧ B.y l j = v.2 then B.w l else 0) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro m _
  simp only [Prod.ext_iff, ite_mul, mul_ite, zero_mul, mul_zero]
  split_ifs <;> first | rfl | tauto

private theorem event_nonneg (A : Sampler O R c r) (i j : O) (u v : H) :
    0 ≤ ∑ l, if A.x l i = u ∧ A.y l j = v then A.w l else 0 :=
  Finset.sum_nonneg fun l _ => ite_nonneg (A.nonneg l) le_rfl

def Sampler.tensor (A : Sampler O R c r) (B : Sampler O T b s) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    Sampler O (par R T) (c*b) (r*s) where
  I := A.I × B.I
  w l := A.w l.1 * B.w l.2
  x l i := (A.x l.1 i, B.x l.2 i)
  y l i := (A.y l.1 i, B.y l.2 i)
  a l i := A.a l.1 i * B.a l.2 i
  nonneg l := mul_nonneg (A.nonneg _) (B.nonneg _)
  mass := by rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum, B.mass, mul_one, A.mass]
  unit l i := by
    rw [star_mul, ← mul_assoc, mul_assoc _ (star _), A.unit, mul_one, B.unit]
  entry l i j := by
    simp only [par, Matrix.of_apply, Complex.ofReal_mul, star_mul]
    rw [← A.entry l.1 i j, ← B.entry l.2 i j]
    ring
  same i u v := by
    rw [pair_event A B i i u v]
    exact mul_le_mul (A.same ..) (B.same ..) (event_nonneg ..) hc
  diff i j h u v := by
    rw [pair_event A B i j u v]
    exact mul_le_mul (A.diff i j h ..) (B.diff i j h ..) (event_nonneg ..) hr

private def unitSampler (O : Type) : Sampler O trivialPair 1 1 where
  I := Unit
  w _ := 1
  x _ _ := ()
  y _ _ := ()
  a _ _ := 1
  nonneg _ := zero_le_one
  mass := by simp
  unit _ _ := by simp
  entry _ _ _ := by simp [trivialPair]
  same _ _ _ := by simp
  diff _ _ _ _ _ := by simp

theorem sample_power {d : ℕ} (hd : 2 ≤ d)
    (S : Sampler O (rho d) ((d:ℝ) * (d-1))⁻¹ ((d:ℝ)^2)⁻¹) (n : ℕ) :
    Nonempty (Sampler O (copies d n) (volume d n)⁻¹ (((d:ℝ)^2)^n)⁻¹) := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  induction n with
  | zero =>
    simp only [volume, pow_zero, inv_one]
    exact ⟨unitSampler O⟩
  | succ n ih =>
    obtain ⟨A⟩ := ih
    have h := S.tensor A (inv_nonneg.mpr (by nlinarith)) (inv_nonneg.mpr (by positivity))
    unfold volume at *
    rw [pow_succ', pow_succ' _ n, mul_inv, mul_inv ((d:ℝ)^2)]
    exact ⟨h⟩

end E17
