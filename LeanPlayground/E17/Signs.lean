module

public import LeanPlayground.E17.Results
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A weak measurement with random signs

The sign of the reference amplitude is fixed. Independent fair signs on
the other coordinates give orthogonal columns. The cubic moment vanishes
even when indices repeat, by simultaneous reversal of all signs.
-/

@[expose] public noncomputable section

namespace E17.Weak

def sgn (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by
  cases b <;> simp [sgn]

@[simp] theorem sgn_sq (b : Bool) : (sgn b)^2 = 1 := by
  cases b <;> simp [sgn]

@[simp] theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by
  rw [← sq, sgn_sq]

/-- Uniform average on a finite outcome type. -/
def avg {Ω : Type} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ a, f a

section
variable {Ω : Type} [Fintype Ω]

theorem avg_add (f g : Ω → ℝ) :
    avg (fun w => f w + g w) = avg f + avg g := by
  simp only [avg, Finset.sum_add_distrib, mul_add]

theorem avg_mul_const (f : Ω → ℝ) (c : ℝ) :
    avg (fun w => f w * c) = avg f * c := by
  simp only [avg, ← Finset.sum_mul, mul_assoc]

theorem avg_const_mul (c : ℝ) (f : Ω → ℝ) :
    avg (fun w => c * f w) = c * avg f := by
  simp only [avg, ← Finset.mul_sum]
  exact mul_left_comm _ _ _

theorem avg_sum {J : Type} [Fintype J] (f : Ω → J → ℝ) :
    avg (fun w => ∑ j, f w j) = ∑ j, avg (fun w => f w j) := by
  simp only [avg, ← Finset.mul_sum]
  rw [Finset.sum_comm]

@[simp] theorem avg_const [Nonempty Ω] (c : ℝ) : avg (fun _ : Ω => c) = c := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp [avg, hn]

theorem avg_neg_eq_zero (e : Ω ≃ Ω) (f : Ω → ℝ) (hf : ∀ w, f (e w) = -f w) :
    avg f = 0 := by
  have he := e.sum_comp f
  simp only [hf, Finset.sum_neg_distrib] at he
  unfold avg
  rw [show (∑ w, f w) = 0 by linarith, mul_zero]

end

variable {I : Type} [Fintype I] [DecidableEq I]

private def flipSigns (p : I → Bool) : (I → Bool) ≃ (I → Bool) where
  toFun w i := if p i then !(w i) else w i
  invFun w i := if p i then !(w i) else w i
  left_inv w := by funext i; cases h : p i <;> simp [h]
  right_inv w := by funext i; cases h : p i <;> simp [h]

theorem avg_sgn (i : I) : avg (fun w : I → Bool => sgn (w i)) = 0 := by
  apply avg_neg_eq_zero (flipSigns (fun _ => true))
  intro w
  exact sgn_not _

theorem avg_sgn_mul (i j : I) :
    avg (fun w : I → Bool => sgn (w i) * sgn (w j)) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    simp
  rw [ite_eq_right hij]
  apply avg_neg_eq_zero (flipSigns (fun k => decide (i = k)))
  intro w
  simp [flipSigns, hij]

theorem avg_sgn_triple (i j k : I) :
    avg (fun w : I → Bool => sgn (w i) * sgn (w j) * sgn (w k)) = 0 := by
  apply avg_neg_eq_zero (flipSigns (fun _ => true))
  intro w
  simp [flipSigns]

/-- The reference coordinate is the vacuum. -/
def sigma {I : Type} (g : I → Bool) : Option I → ℝ
  | none => 1
  | some i => sgn (g i)

theorem avg_sigma_mul (t u : Option I) :
    avg (fun g : I → Bool => sigma g t * sigma g u) = if t = u then 1 else 0 := by
  cases t <;> cases u <;> simp [sigma, avg_sgn, avg_sgn_mul]

theorem sum_sigma_mul (t u : Option I) :
    (∑ g : I → Bool, sigma g t * sigma g u) =
      if t = u then (Fintype.card (I → Bool) : ℝ) else 0 := by
  have hn : (Fintype.card (I → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have h := avg_sigma_mul t u
  unfold avg at h
  replace h := congrArg (fun x => (Fintype.card (I → Bool) : ℝ) * x) h
  simp only [mul_inv_cancel_left₀ hn] at h
  rw [h]
  split <;> simp

def a0 : ℝ := 1 / Real.sqrt 2

def a (I : Type) [Fintype I] : ℝ := 1 / Real.sqrt (2 * (Fintype.card I : ℝ))

def amp {I : Type} [Fintype I] (g : I → Bool) (s : I → ℝ) : ℝ :=
  a0 + a I * ∑ i, sgn (g i) * s i

theorem a0_sq : a0^2 = 1 / 2 := by
  rw [a0, div_pow, one_pow, Real.sq_sqrt (by positivity)]

theorem a_sq (I : Type) [Fintype I] : (a I)^2 = 1 / (2 * (Fintype.card I : ℝ)) := by
  rw [a, div_pow, one_pow, Real.sq_sqrt (by positivity)]

theorem a_norm (I : Type) [Fintype I] [Nonempty I] :
    a0^2 + (Fintype.card I : ℝ) * (a I)^2 = 1 := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [a0_sq, a_sq]
  field_simp
  ring

private def lin (s : I → ℝ) (g : I → Bool) : ℝ := ∑ i, sgn (g i) * s i

private theorem avg_lin (s : I → ℝ) : avg (lin s) = 0 := by
  unfold lin
  rw [avg_sum]
  simp only [avg_mul_const, avg_sgn, zero_mul, Finset.sum_const_zero]

private theorem avg_lin_sign (s : I → ℝ) (i : I) :
    avg (fun g => lin s g * sgn (g i)) = s i := by
  unfold lin
  simp only [Finset.sum_mul, avg_sum]
  have hp (j : I) (w : I → Bool) :
      sgn (w j) * s j * sgn (w i) = sgn (w j) * sgn (w i) * s j := mul_right_comm ..
  simp only [hp, avg_mul_const, avg_sgn_mul, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']

private theorem avg_lin_sq (s : I → ℝ) :
    avg (fun g => (lin s g)^2) = ∑ i, (s i)^2 := by
  have h (g : I → Bool) :
      (lin s g)^2 = ∑ i, lin s g * sgn (g i) * s i := by
    rw [sq]
    conv_lhs => rhs; unfold lin
    simp only [Finset.mul_sum, mul_assoc]
  simp only [h, avg_sum, avg_mul_const, avg_lin_sign, ← sq]

private theorem avg_lin_sq_sign (s : I → ℝ) (i : I) :
    avg (fun g => (lin s g)^2 * sgn (g i)) = 0 := by
  apply avg_neg_eq_zero (flipSigns (fun _ => true))
  intro g
  simp [lin, flipSigns, Finset.sum_neg_distrib]

/-- Second moment of an affine function of independent fair signs. -/
theorem avg_affine_sq (c d : ℝ) (s : I → ℝ) :
    avg (fun g : I → Bool => (c + d * ∑ i, sgn (g i) * s i)^2) =
      c^2 + (∑ i, (s i)^2) * d^2 := by
  have h (g : I → Bool) : (c + d * ∑ i, sgn (g i) * s i)^2 =
      c^2 + (2*c*d) * lin s g + (lin s g)^2 * d^2 := by
    unfold lin
    ring
  simp only [h, avg_add, avg_const, avg_const_mul, avg_lin, avg_mul_const, avg_lin_sq,
    mul_zero, add_zero]

/-- Correlation between the squared amplitude and one of its signs. -/
theorem avg_affine_sq_sign (c d : ℝ) (s : I → ℝ) (i : I) :
    avg (fun g : I → Bool => (c + d * ∑ j, sgn (g j) * s j)^2 * sgn (g i)) =
      2 * c * d * s i := by
  have h (g : I → Bool) : (c + d * ∑ j, sgn (g j) * s j)^2 * sgn (g i) =
      c^2 * sgn (g i) + (2*c*d) * (lin s g * sgn (g i)) +
        ((lin s g)^2 * sgn (g i)) * d^2 := by
    unfold lin
    ring
  simp only [h, avg_add, avg_const_mul, avg_sgn, avg_lin_sign, avg_mul_const,
    avg_lin_sq_sign, mul_zero, zero_mul, zero_add, add_zero]

theorem avg_amp_sq [Nonempty I] (s : I → ℝ) (hs : ∀ i, s i * s i = 1) :
    avg (fun g => amp g s ^ 2) = 1 := by
  unfold amp
  rw [avg_affine_sq]
  have h : (∑ i, (s i)^2) = (Fintype.card I : ℝ) := by simp [sq, hs]
  rw [h, a_norm]

theorem avg_amp_sq_sign (s : I → ℝ) (i : I) :
    avg (fun g => amp g s ^ 2 * sgn (g i)) = 2 * a0 * a I * s i :=
  avg_affine_sq_sign a0 (a I) s i

end E17.Weak
