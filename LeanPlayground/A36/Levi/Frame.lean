module

public import LeanPlayground.A36.Levi.Quadratic
public import LeanPlayground.A36.Levi.Primitive
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring

/-!
# Orthonormal frames of logarithmic velocities

The diagonal minor of the polynomial fields stays invertible off the
denominator locus. At such a point the logarithmic velocities span a
space of the required dimension. Taking an orthonormal basis keeps the
quadratic inequality and puts the resulting frames in a compact set.
-/

@[expose] public noncomputable section

namespace A36.Levi

open Finset Module MvPolynomial

/-- Extract an orthonormal frame from the logarithmic velocities. -/
theorem frame {n r : ℕ} [NeZero n] {z x : ZMod n → ℂ}
    (hx : x ∈ locus z) (ht : ∀ y ∈ locus z, Torus y)
    (s : Fin r → ZMod n)
    (V : Fin r → ZMod n → MvPolynomial (ZMod n) Coeff)
    (hV : ∀ i P, P ∈ ideal z → (∑ j, V i j * pderiv j P) ∈ ideal z)
    (D : MvPolynomial (ZMod n) Coeff) (hD : aeval x D ≠ 0)
    (hdiag : ∀ i j, aeval z (V i (s j)) = if i = j then aeval z D else 0)
    (A : ZMod n → ZMod n → ℝ)
    (hA : ∀ c, 0 ≤ form A (fun j => vel V c x j / x j)) :
    ∃ a : Fin r → EuclideanSpace ℂ (ZMod n), Orthonormal ℂ a ∧
      (∀ l, Primitive (a l)) ∧ ∀ l, 0 ≤ form A (a l) := by
  have hd (i j : Fin r) : aeval x (V i (s j)) = if i = j then aeval x D else 0 := by
    by_cases hij : i = j
    · rw [ite_eq_left hij]
      exact locus_eq hx _ _ (by simpa [hij] using hdiag i j)
    · rw [ite_eq_right hij]
      exact hx _ (mem_ideal.mpr (by simpa [hij] using hdiag i j))
  let F : (Fin r → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (ZMod n) :=
    { toFun := fun c => WithLp.toLp 2 fun j => vel V c x j / x j
      map_add' := by
        intro c d
        ext j
        simp [vel, add_mul, sum_add_distrib, add_div]
      map_smul' := by
        intro u c
        ext j
        simp [vel, mul_assoc, ← mul_sum, mul_div_assoc] }
  have hs (c : Fin r → ℂ) (j : Fin r) :
      F c (s j) = c j * aeval x D / x (s j) := by
    change vel V c x (s j) / x (s j) = _
    simp [vel, hd]
  have hi : Function.Injective F := by
    intro c d h
    funext j
    exact mul_right_cancel₀ hD ((div_left_inj₀ ((ht x hx).nz (s j))).mp
      (by rw [← hs, ← hs, h]))
  have hr : finrank ℂ F.range = r := by
    rw [LinearMap.finrank_range_of_inj hi, finrank_pi, Fintype.card_fin]
  let b := stdOrthonormalBasis ℂ F.range
  let e := finCongr hr.symm
  let a : Fin r → EuclideanSpace ℂ (ZMod n) := (F.range.subtypeₗᵢ ∘ b) ∘ e
  have ha : Orthonormal ℂ a :=
    (b.orthonormal.comp_linearIsometry F.range.subtypeₗᵢ).comp e e.injective
  have h (l : Fin r) : Primitive (a l) ∧ 0 ≤ form A (a l) := by
    have hm : a l ∈ F.range := (b (e l)).property
    obtain ⟨c, hc⟩ := hm
    rw [← hc]
    exact ⟨primitive_vel V c hV ht hx, hA c⟩
  exact ⟨a, ha, fun l => (h l).1, fun l => (h l).2⟩

/-- The space of orthonormal primitive frames is compact. -/
theorem frame_compact (n r : ℕ) [NeZero n] :
    IsCompact {a : Fin r → EuclideanSpace ℂ (ZMod n) |
      Orthonormal ℂ a ∧ ∀ l, Primitive (a l)} := by
  refine (isCompact_closedBall (0 : Fin r → EuclideanSpace ℂ (ZMod n)) 1).of_isClosed_subset ?_ ?_
  · rw [Set.ofPred_and]
    apply IsClosed.inter
    · simp only [orthonormal_iff_ite, Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
    · simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => (Primitive.closed n).preimage
        (f := fun a : Fin r → EuclideanSpace ℂ (ZMod n) => (a i).ofLp) ?_
      exact continuous_pi fun j => (PiLp.continuous_apply _ _ j).comp (continuous_apply i)
  · rintro a ⟨ha, _⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (ha.norm_eq_one i).le

/-- A unit primitive vector has a fixed total squared pairwise distance. -/
theorem form_const {n : ℕ} [NeZero n] (hn : 1 < n)
    (v : EuclideanSpace ℂ (ZMod n)) (hv : Primitive v) (hv1 : ‖v‖ = 1) :
    form (fun _ _ => 1) v = 2 * (n : ℝ) := by
  have h (i : ZMod n) : (∑ j, ‖v i - v j‖ ^ 2) = n * ‖v i‖ ^ 2 + 1 := by
    simp only [@norm_sub_sq ℂ, RCLike.re_to_complex, sum_add_distrib, sum_sub_distrib,
      ← mul_sum, ← Complex.re_sum, ← inner_sum, hv.zero hn, inner_zero_right,
      Complex.zero_re, mul_zero, sub_zero, ← EuclideanSpace.norm_sq_eq, hv1, one_pow,
      sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  simp only [form, one_mul, h, sum_add_distrib, ← mul_sum, ← EuclideanSpace.norm_sq_eq,
    hv1, one_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  ring

end A36.Levi
