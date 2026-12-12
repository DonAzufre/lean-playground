module

public import LeanPlayground.E17.PoincareSplit

/-! # Energy identities for the sum of exchanges with a single slot -/

@[expose] public noncomputable section
namespace E17.Refine.Poincare

variable {m : ℕ}

def flipEquiv (i j : Rep m) : Equiv.Perm (Row m) :=
  ⟨flip i j, flip i j, flip_twice i j, flip_twice i j⟩

def diff (u : Row m → ℂ) (i j : Rep m) : ℝ :=
  ∑ x, ‖u x - u (flip i j x)‖^2

def rowSum (s : Finset (Rep m)) (u : Row m → ℂ) (i : Rep m) :=
  ∑ j ∈ s, diff u i j

theorem gram_self (u : Row m → ℂ) : gram u u = energy u := by
  unfold gram
  rw [dotProduct_comm]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.re_sum,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq, energy]

theorem gram_add (u v w : Row m → ℂ) : gram (u+v) w = gram u w + gram v w := by
  rw [gram, star_add, add_dotProduct, Complex.add_re]
  rfl

theorem gram_add' (u v w : Row m → ℂ) : gram u (v+w) = gram u v + gram u w := by
  rw [gram, dotProduct_add, Complex.add_re]
  rfl

theorem gram_comm (u v : Row m → ℂ) : gram u v = gram v u := by
  simp only [gram, dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem diff_id (u : Row m → ℂ) (i j : Rep m) :
    diff u i j = 2 * energy u - 2 * gram (u ∘ flip i j) u := by
  have he : (∑ x, ‖u (flip i j x)‖^2) = energy u :=
    Equiv.sum_comp (flipEquiv i j) (fun x => ‖u x‖^2)
  rw [two_mul, ← he]
  conv_rhs => lhs; rhs; rw [he]
  simp only [diff, energy, gram, dotProduct, Pi.star_apply, Function.comp_apply, Complex.re_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private theorem sumFlip_gram (s : Finset (Rep m)) (i : Rep m) (u v : Row m → ℂ) :
    gram (sumFlip s i u) v = ∑ j ∈ s, gram (u ∘ flip i j) v := by
  simp only [gram, dotProduct, Pi.star_apply, sumFlip, star_sum, Finset.sum_mul,
    Complex.re_sum, Function.comp_apply]
  exact Finset.sum_comm

theorem sumFlip_comm (s : Finset (Rep m)) (i : Rep m) (u v : Row m → ℂ) :
    gram (sumFlip s i u) v = gram (sumFlip s i v) u := by
  rw [sumFlip_gram, sumFlip_gram]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gram_comm (u ∘ _)]
  unfold gram dotProduct
  congr 1
  refine Fintype.sum_equiv (flipEquiv i j) _ _ fun x => ?_
  change star (v x) * u (flip i j x) =
    star (v (flip i j (flip i j x))) * u (flip i j x)
  rw [flip_twice]

theorem row_id (s : Finset (Rep m)) (i : Rep m) (u : Row m → ℂ) :
    rowSum s u i = s.card * (2 * energy u) - 2 * gram (sumFlip s i u) u := by
  simp only [rowSum, diff_id, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, sumFlip_gram]

end E17.Refine.Poincare
