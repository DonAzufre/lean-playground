module

public import LeanPlayground.E17.Signs
public import LeanPlayground.E17.WeakCompress
import Mathlib.Tactic.Ring

/-!
# A coherent weak filter from one entangled register

Alice permutes the reference coordinate and reports both the permutation
and a sign pattern. Bob cancels her pattern and reports a fresh one. The
first report disappears after contraction with the shared Bell projector.
-/

@[expose] public noncomputable section

namespace E17.Weak

open Matrix

/-- The branch operator retains the data registers. Outcome probabilities
are incorporated into the trace of the unnormalised state and the uniform
average over the reported sign patterns. -/
def weakFilter {H I : Type} [Fintype I] (q : I → H → ℝ) (g : I → Bool) (R : Bi H) : Bi H :=
  Matrix.of fun x y => ((amp g (fun i => q i x.1 * q i x.2) *
    amp g (fun i => q i y.1 * q i y.2) : ℝ) : ℂ) * R x y

variable {H I : Type} [Fintype I] [DecidableEq I]

def phase (q : I → H → ℝ) : Option I → H → ℝ
  | none => fun _ => 1
  | some i => q i

def refWeight (I : Type) [Fintype I] : Option I → ℝ
  | none => a0
  | some _ => a I

private theorem sum_weight [Nonempty I] (t : Option I) :
    ∑ j : Option I, (refWeight I (Equiv.swap none j t)) ^ 2 = 1 := by
  have hw (j : Option I) : (refWeight I (Equiv.swap none j t)) ^ 2 =
      (a I)^2 + if t = j then a0^2 - (a I)^2 else 0 := by
    by_cases e : t = j
    · subst j
      simp [refWeight]
    have he : Equiv.swap none j t ≠ none := by
      intro h
      exact e ((Equiv.swap none j).injective (h.trans (Equiv.swap_apply_right none j).symm))
    cases h : Equiv.swap none j t with
    | none => exact False.elim (he h)
    | some i => simp [refWeight, e]
  simp only [hw, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_option, Nat.cast_add, Nat.cast_one, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  linarith [a_norm I]

omit [Fintype I] [DecidableEq I] in
theorem sigma_sq (g : I → Bool) (t : Option I) :
    (sigma g t)^2 = 1 := by
  cases t <;> simp [sigma]

omit [Fintype I] [DecidableEq I] in
private theorem phase_sq (q : I → H → ℝ) (hq : ∀ i x, q i x * q i x = 1)
    (t : Option I) (x : H) : (phase q t x)^2 = 1 := by
  cases t <;> simp [phase, sq, hq]

/-- A sign transform on the auxiliary register with data-dependent real
column weights, after a swap of the reference coordinate. -/
def wave (j : Option I) (w : Option I → H → ℝ) (h : I → Bool)
    (t : Option I) (x : H) : ℝ :=
  (w (Equiv.swap none j t) x * sigma h (Equiv.swap none j t)) /
    Real.sqrt (Fintype.card (I → Bool) : ℝ)

private theorem wave_inner (j : Option I) (w : Option I → H → ℝ) (t u : Option I) (x : H) :
    (∑ h : I → Bool, wave j w h t x * wave j w h u x) =
      if t = u then (w (Equiv.swap none j t) x)^2 else 0 := by
  let p := Equiv.swap none j
  have hw (h : I → Bool) :
      wave j w h t x * wave j w h u x =
      ((w (p t) x * w (p u) x) / (Fintype.card (I → Bool) : ℝ)) *
        (sigma h (p t) * sigma h (p u)) := by
    unfold wave
    rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
    dsimp [p]
    ring
  simp only [hw, ← Finset.mul_sum, sum_sigma_mul, EmbeddingLike.apply_eq_iff_eq]
  by_cases e : t = u
  · subst u
    simp [sq, p]
  simp [e]

variable [Fintype H] [DecidableEq H]

omit [Fintype I] in
theorem complete_compress {L : Type} [Fintype L]
    (f : L → Option I → H → ℝ)
    (hf : ∀ t u : Option I, ∀ x : H,
      ∑ l, f l t x * f l u x = if t = u then 1 else 0) :
    Complete (fun l => compress (f l)) := by
  unfold Complete
  ext ⟨t,x⟩ ⟨u,y⟩
  by_cases e : x = y
  · subst y
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      compress, Matrix.of_apply, apply_ite (star : ℂ → ℂ), star_zero, Complex.star_def,
      Complex.conj_ofReal, mul_ite, ite_mul, zero_mul, mul_zero, ite_true,
      Finset.sum_ite_eq', Finset.mem_univ, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
      hf, Matrix.one_apply, Prod.mk.injEq, and_true]
    split <;> simp_all
  simp [Matrix.sum_apply, Matrix.mul_apply, compress, apply_ite (star : ℂ → ℂ),
    mul_ite, ite_mul, e, Ne.symm e]

def alice (q : I → H → ℝ) (r : Option I × (I → Bool)) :
    Option I → H → ℝ :=
  wave r.1 (fun t x => refWeight I t * phase q t x) r.2

private def bob (q : I → H → ℝ) (r : Option I × (I → Bool)) (g : I → Bool) :
    Option I → H → ℝ :=
  wave r.1 (fun t x => sigma r.2 t * phase q t x) g

theorem alice_complete [Nonempty I] (q : I → H → ℝ) (hq : ∀ i x, q i x * q i x = 1) :
    Complete (fun r => compress (alice q r)) := by
  apply complete_compress (alice q)
  intro t u x
  rw [Fintype.sum_prod_type]
  by_cases e : t = u <;> simp [alice, wave_inner, mul_pow, phase_sq q hq, e, sum_weight, -Fintype.sum_option]

private theorem bob_complete (q : I → H → ℝ) (hq : ∀ i x, q i x * q i x = 1)
    (r : Option I × (I → Bool)) : Complete (fun g => compress (bob q r g)) := by
  apply complete_compress (bob q r)
  intro t u x
  simp only [bob, wave_inner, mul_pow, phase_sq q hq, sigma_sq, mul_one]

omit [Fintype H] [DecidableEq H] in
private theorem effective_amp (q : I → H → ℝ) (r : Option I × (I → Bool)) (g : I → Bool)
    (x y : H) :
    (∑ t, alice q r t x * bob q r g t y) =
      (Fintype.card (I → Bool) : ℝ)⁻¹ * amp g (fun i => q i x * q i y) := by
  let p := Equiv.swap none r.1
  let w := fun t => refWeight I t * (sigma g t * (phase q t x * phase q t y))
  have hw (t : Option I) :
      alice q r t x * bob q r g t y = (Fintype.card (I → Bool) : ℝ)⁻¹ * w (p t) := by
    unfold alice bob wave
    rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
    dsimp [w, p]
    calc
      _ = (sigma r.2 (Equiv.swap none r.1 t))^2 *
          ((Fintype.card (I → Bool) : ℝ)⁻¹ * w (p t)) := by dsimp [w, p]; ring
      _ = _ := by rw [sigma_sq, one_mul]
  simp only [hw, ← Finset.mul_sum, Equiv.sum_comp]
  rw [Fintype.sum_option]
  simp [w, refWeight, sigma, phase, amp, Finset.mul_sum]

private def branchScale (I : Type) [Fintype I] [DecidableEq I] : ℝ :=
  (Fintype.card (Option I) : ℝ)⁻¹ * (Fintype.card (I → Bool) : ℝ)⁻¹ ^ 2

private theorem act_weak (q : I → H → ℝ) (r : Option I × (I → Bool)) (g : I → Bool)
    (R : Bi H) :
    act (compress (alice q r)) (compress (bob q r g)) (par (bellProj (Option I)) R) =
      branchScale I • weakFilter q g R := by
  ext x y
  rw [act_compress, effective_amp, effective_amp]
  simp only [Matrix.smul_apply, Complex.real_smul, weakFilter, Matrix.of_apply,
    ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  unfold branchScale
  ring

private theorem sum_score (f : (I → Bool) → ℝ) :
    (∑ _ : Option I × (I → Bool), ∑ g, branchScale I * f g) = avg f := by
  have hc : (Fintype.card (I → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have ho : (Fintype.card (Option I) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod,
    Nat.cast_mul, ← Finset.mul_sum, avg, branchScale]
  field_simp

/-- A weak filter realised by one round of local measurements and classical
communication. The shared auxiliary register has dimension `#I + 1`. -/
theorem weak_measure [Nonempty I] (q : I → H → ℝ) (hq : ∀ i x, q i x * q i x = 1)
    (R : Bi H) {k : ℕ} (f : (I → Bool) → ℝ) (h : ∀ g, Score k (weakFilter q g R) (f g)) :
    Score k (par (bellProj (Option I)) R) (avg f) := by
  rw [← sum_score f]
  apply Score.round (A := fun r => compress (alice q r))
    (B := fun r g => compress (bob q r g)) (s := fun _ g => branchScale I * f g)
    (alice_complete q hq) (bob_complete q hq)
  intro r g
  rw [act_weak]
  exact (h g).scale _

end E17.Weak
