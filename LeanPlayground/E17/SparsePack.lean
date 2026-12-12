module

public import LeanPlayground.E17.Sparse

/-!
# From a sampler to a weighted family of product operators

Rows are allowed to select the same input more than once. The effect on
each basis pair counts all such occurrences, while the Bell overlap sums
coherently over all pairs of equal-output labels.
-/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped Kronecker

variable {H O : Type} [DecidableEq H]

private theorem pair_pick (x y : O → H) (a : O → ℂ) (z : O × O) (u : H × H) :
    (pick x a ⊗ₖ pick y (fun _ => 1)) z u =
      if (x z.1, y z.2) = u then a z.1 else 0 := by
  by_cases h : x z.1 = u.1 <;>
    simp [Matrix.kroneckerMap_apply, pick, Prod.ext_iff, h]

private theorem pair_entry [Fintype H] (x y : O → H) (a : O → ℂ)
    (R : Bi H) (i j : O) :
    act (pick x a) (pick y (fun _ => 1)) R (i,i) (j,j) =
      a i * R (x i, y i) (x j, y j) * star (a j) := by
  simp only [act, Matrix.kronecker, Matrix.mul_apply, Matrix.conjTranspose_apply,
    pair_pick, apply_ite (star : ℂ → ℂ), star_zero, ite_mul, mul_ite,
    zero_mul, mul_zero, Fintype.sum_ite_eq]

namespace Sampler

variable {R : Bi H} {c r : ℝ} (S : Sampler O R c r) (t : ℝ)

private def amp (l : S.I) (i : O) : ℂ := ↑(Real.sqrt (t * S.w l)) * S.a l i

private theorem amp_unit (ht : 0 ≤ t) (l : S.I) (i : O) :
    star (S.amp t l i) * S.amp t l i = ↑(t * S.w l) := by
  rw [amp, star_mul, show star ((Real.sqrt (t * S.w l)) : ℂ) =
    ↑(Real.sqrt (t * S.w l)) by simp]
  rw [mul_comm _ (S.a l i), mul_mul_mul_comm, S.unit, one_mul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (mul_nonneg ht (S.nonneg l))]

private theorem amp_entry (ht : 0 ≤ t) (l : S.I) (i j : O) :
    S.amp t l i * R (S.x l i, S.y l i) (S.x l j, S.y l j) * star (S.amp t l j) =
      ↑(t * S.w l * c) := by
  let s : ℂ := Real.sqrt (t * S.w l)
  have hs : star s = s := by simp [s]
  have h : s * s = ↑(t * S.w l) := by
    rw [show s = (Real.sqrt (t * S.w l) : ℂ) from rfl, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (mul_nonneg ht (S.nonneg l))]
  rw [amp, amp, star_mul, hs, Complex.ofReal_mul _ c, ← h, ← S.entry l i j]
  dsimp only [s]
  ring

variable [Fintype H] [Fintype O]

theorem pack (ht : 0 ≤ t) :
    ∃ (A B : S.I → Matrix O H ℂ) (w : H × H → ℝ),
      (∀ i, RowSparse (A i)) ∧ (∀ i, RowSparse (B i)) ∧
      (∑ i, (A i ⊗ₖ B i)ᴴ * (A i ⊗ₖ B i) = Matrix.diagonal (fun x => (w x : ℂ))) ∧
      (∀ u, w u = t * ∑ i : O, ∑ j : O, ∑ l,
        if S.x l i = u.1 ∧ S.y l j = u.2 then S.w l else 0) ∧
      overlap (∑ i, act (A i) (B i) R) = t * (Fintype.card O : ℝ)^2 * c := by
  let A (l : S.I) := pick (S.x l) (S.amp t l)
  let B (l : S.I) := pick (S.y l) (fun _ => 1)
  let w (u : H × H) := t * ∑ i : O, ∑ j : O, ∑ l,
    if S.x l i = u.1 ∧ S.y l j = u.2 then S.w l else 0
  refine ⟨A, B, w, fun l => ⟨_, _, rfl⟩, fun l => ⟨_, _, rfl⟩, ?_, fun _ => rfl, ?_⟩
  · ext u v
    rw [Matrix.sum_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, A, B, pair_pick,
      Fintype.sum_prod_type]
    by_cases e : u = v
    · subst v
      rw [Matrix.diagonal_apply_eq]
      simp only [w, Finset.mul_sum, Complex.ofReal_sum]
      rw [← Finset.sum_comm_cycle]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun l _ => ?_
      by_cases h : (S.x l i, S.y l j) = u
      · rw [ite_eq_left h, ite_eq_left (Prod.ext_iff.mp h), S.amp_unit t ht]
      · rw [ite_eq_right h, ite_eq_right (mt Prod.ext_iff.mpr h)]
        simp
    · rw [Matrix.diagonal_apply_ne _ e]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun j _ => ?_
      by_cases h : (S.x l i, S.y l j) = u
      · simp [h, e]
      · simp [h]
  · have he (i j : O) : (∑ l, act (A l) (B l) R) (i,i) (j,j) = ↑(t * c) := by
      rw [Matrix.sum_apply]
      simp only [A, B, pair_entry, S.amp_entry t ht, ← Complex.ofReal_sum,
        ← Finset.sum_mul, ← Finset.mul_sum, S.mass, mul_one]
    simp [overlap, he, nsmul_eq_mul]
    ring

end Sampler
end E17
