module

public import LeanPlayground.E17.WeakMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Steering with a data-dependent measurement

Alice uses the same reference coordinate and random signs as in the
weak measurement. Bob chooses a real isometry for each data value and
reports a row of that isometry.
-/

@[expose] public noncomputable section

namespace E17.Weak

variable {H I : Type} [Fintype I]

/-- Coherent sum of the reference amplitude and the signed coordinates. -/
def steerAmp (q : I → H → ℝ) (B : Option I → H → ℝ) (x y : H) : ℝ :=
  a0 * B none y + a I * ∑ i, q i x * B (some i) y

/-- The output corresponding to a row of Bob's measurement. -/
def steerFilter (q : I → H → ℝ) (B : Option I → H → ℝ) (R : Bi H) : Bi H :=
  Matrix.of fun x y => ((steerAmp q B x.1 x.2 * steerAmp q B y.1 y.2 : ℝ) : ℂ) * R x y

variable [DecidableEq I]

private def steerBob (r : Option I × (I → Bool)) (B : Option I → H → ℝ) (m : ℝ)
    (t : Option I) (y : H) : ℝ :=
  sigma r.2 (Equiv.swap none r.1 t) * B (Equiv.swap none r.1 t) y / Real.sqrt m

private theorem steer_contraction (q : I → H → ℝ) (r : Option I × (I → Bool))
    (B : Option I → H → ℝ) (m : ℝ) (x y : H) :
    (∑ t, alice q r t x * steerBob r B m t y) =
      steerAmp q B x y / (Real.sqrt (Fintype.card (I → Bool)) * Real.sqrt m) := by
  let p := Equiv.swap none r.1
  let w := fun t => refWeight I t * (phase q t x * B t y)
  have hw (t : Option I) :
      alice q r t x * steerBob r B m t y =
      w (p t) / (Real.sqrt (Fintype.card (I → Bool)) * Real.sqrt m) := by
    unfold alice wave steerBob
    rw [div_mul_div_comm]
    congr 1
    calc
      _ = (sigma r.2 (p t))^2 * w (p t) := by dsimp [w, p]; ring
      _ = _ := by rw [sigma_sq, one_mul]
  simp only [hw, div_eq_mul_inv, ← Finset.sum_mul, Equiv.sum_comp]
  rw [Fintype.sum_option]
  simp [w, refWeight, phase, steerAmp, Finset.mul_sum]

private def steerScale (I : Type) [Fintype I] [DecidableEq I] (m : ℝ) : ℝ :=
  (Fintype.card (Option I) : ℝ)⁻¹ * (Fintype.card (I → Bool) : ℝ)⁻¹ * m⁻¹

variable [Fintype H] [DecidableEq H]

private theorem act_steer (q : I → H → ℝ) (r : Option I × (I → Bool)) (B : Option I → H → ℝ)
    (m : ℝ) (hm : 0 < m) (R : Bi H) :
    act (compress (alice q r)) (compress (steerBob r B m)) (par (bellProj (Option I)) R) =
      steerScale I m • steerFilter q B R := by
  ext x y
  rw [act_compress, steer_contraction, steer_contraction]
  simp only [Matrix.smul_apply, Complex.real_smul, steerFilter, Matrix.of_apply,
    ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  rw [mul_assoc, div_mul_div_comm, ← sq, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt hm.le]
  unfold steerScale
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

variable {L : Type} [Fintype L]

omit [Fintype I] in
private theorem steer_complete (B : L → Option I → H → ℝ) (m : ℝ) (hm : 0 < m)
    (hb : ∀ t u y, (∑ l, B l t y * B l u y) = if t = u then m else 0)
    (r : Option I × (I → Bool)) : Complete (fun l => compress (steerBob r (B l) m)) := by
  apply complete_compress (fun l => steerBob r (B l) m)
  intro t u y
  let p := Equiv.swap none r.1
  have hw (l : L) : steerBob r (B l) m t y * steerBob r (B l) m u y =
      (sigma r.2 (p t) * sigma r.2 (p u) / m) * (B l (p t) y * B l (p u) y) := by
    unfold steerBob
    rw [div_mul_div_comm, Real.mul_self_sqrt hm.le]
    dsimp [p]
    ring
  simp only [hw, ← Finset.mul_sum, hb, EmbeddingLike.apply_eq_iff_eq]
  by_cases e : t = u
  · subst u
    rw [ite_eq_left rfl, ite_eq_left rfl, ← sq, sigma_sq, div_mul_cancel₀ _ hm.ne']
  simp [e]

private theorem steer_sum (I : Type) [Fintype I] [DecidableEq I] (m : ℝ) (f : L → ℝ) :
    (∑ _ : Option I × (I → Bool), ∑ l, steerScale I m * f l) = m⁻¹ * ∑ l, f l := by
  have hc : (Fintype.card (I → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have ho : (Fintype.card (Option I) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
    Nat.cast_mul, ← Finset.mul_sum, steerScale]
  field_simp

/-- Bob's measurement can vary coherently with his data register. If the
columns are orthogonal of squared norm `m` at each data value, the sum of
the continuation scores carries a single factor `1 / m`. -/
theorem steer [Nonempty I] (q : I → H → ℝ) (hq : ∀ i x, q i x * q i x = 1)
    (B : L → Option I → H → ℝ) (m : ℝ) (hm : 0 < m)
    (hb : ∀ t u y, (∑ l, B l t y * B l u y) = if t = u then m else 0)
    (R : Bi H) {k : ℕ} (f : L → ℝ) (h : ∀ l, Score k (steerFilter q (B l) R) (f l)) :
    Score k (par (bellProj (Option I)) R) (m⁻¹ * ∑ l, f l) := by
  rw [← steer_sum I m f]
  apply Score.round (A := fun r => compress (alice q r))
    (B := fun r l => compress (steerBob r (B l) m)) (s := fun _ l => steerScale I m * f l)
    (alice_complete q hq) (steer_complete B m hm hb)
  intro r l
  rw [act_steer q r _ m hm]
  exact (h l).scale _

end E17.Weak
