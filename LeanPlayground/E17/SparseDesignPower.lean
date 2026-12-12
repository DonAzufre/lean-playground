module

public import LeanPlayground.E17.SparseDesign
public import LeanPlayground.E17.SparsePower

/-!
# Independent products of orientation designs

A difference is missed by the joint code exactly when both components
miss it. Conditional on the two codes, the sampler weights factor.
Consequently the point probabilities also multiply after averaging.
-/

@[expose] public noncomputable section
namespace E17

variable {k : ℕ} {T : Type} {Δ : Out k → Out k → Option T}
  {H J : Type} [DecidableEq H] [DecidableEq J]
  {R : Bi H} {U : Bi J} {c b r s p q : ℝ}

private theorem filter_product {I L : Type} [Fintype I] [Fintype L]
    (w : I → ℝ) (v : L → ℝ) (f : I → Bool) (g : L → Bool) :
    (∑ l : I × L, if f l.1 && g l.2 then w l.1 * v l.2 else 0) =
      (∑ i, if f i then w i else 0) * (∑ j, if g j then v j else 0) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases f i <;> cases g j <;> simp

private def tensorOne (A : Sampler (Out k) R c 1) (B : Sampler (Out k) U b 1)
    (hc : 0 ≤ c) : Sampler (Out k) (par R U) (c * b) 1 :=
  let S := A.tensor B hc zero_le_one
  { S with diff := fun i j h u v => (S.diff i j h u v).trans (by simp) }

private def Design.tensor (A : Design k T Δ R c r p) (B : Design k T Δ U b s q)
    (hc : 0 ≤ c) (hr : 0 ≤ r) : Design k T Δ (par R U) (c * b) (r * s) (p * q) where
  I := A.I × B.I
  w l := A.w l.1 * B.w l.2
  miss l t := A.miss l.1 t && B.miss l.2 t
  S l := tensorOne (A.S l.1) (B.S l.2) hc
  nonneg l := mul_nonneg (A.nonneg _) (B.nonneg _)
  mass := by rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum, B.mass, mul_one, A.mass]
  prob t := by
    rw [filter_product A.w B.w (fun a => A.miss a t) (fun b => B.miss b t), A.prob, B.prob]
  zero l i j t hij h a := by
    simp only [par, Matrix.of_apply, tensorOne, Sampler.tensor]
    rcases Bool.and_eq_false_iff.mp h with h | h
    · rw [A.zero l.1 i j t hij h, zero_mul]
    · rw [B.zero l.2 i j t hij h, mul_zero]
  diff i j hij u v := by
    refine le_trans ?_ (mul_le_mul (A.diff i j hij u.1 v.1) (B.diff i j hij u.2 v.2)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (B.nonneg _) (event_nonneg ..)) hr)
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun l _ => ?_
    erw [pair_event (A.S a) (B.S l) i j u v]
    exact le_of_eq (mul_mul_mul_comm _ _ _ _)

private def emptyDesign (k : ℕ) (T : Type) (Δ : Out k → Out k → Option T) :
    Design k T Δ trivialPair 1 1 1 where
  I := Unit
  w _ := 1
  miss _ _ := true
  S _ := unitSampler (Out k)
  nonneg _ := zero_le_one
  mass := by simp
  prob _ := by simp
  zero _ _ _ _ _ h := by contradiction
  diff i j h u v := by
    simpa using (unitSampler (Out k)).diff i j h u v

/-- Repeating the single-site design independently makes the joint miss
probability and the unequal-index point-probability bound decay as powers. -/
theorem design_power {d k : ℕ} {T : Type} {Δ : Out k → Out k → Option T} (hd : 2 ≤ d)
    (S : Design k T Δ (rho d) ((d : ℝ) * (d - 1))⁻¹ ((d : ℝ) ^ 2)⁻¹ (1 - (d : ℝ)⁻¹))
    (n : ℕ) : Nonempty (Design k T Δ (copies d n) (volume d n)⁻¹
      (((d : ℝ) ^ 2) ^ n)⁻¹ ((1 - (d : ℝ)⁻¹) ^ n)) := by
  have hd' : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  induction n with
  | zero =>
    simp only [volume, pow_zero, inv_one]
    exact ⟨emptyDesign k T Δ⟩
  | succ n ih =>
    obtain ⟨A⟩ := ih
    have h := S.tensor A (inv_nonneg.mpr (by nlinarith)) (inv_nonneg.mpr (by positivity))
    unfold volume at *
    rw [pow_succ', pow_succ' _ n, pow_succ' _ n, mul_inv, mul_inv ((d : ℝ) ^ 2)]
    exact ⟨h⟩

end E17
