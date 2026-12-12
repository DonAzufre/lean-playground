module

public import LeanPlayground.A36.Fourier
public import LeanPlayground.A36.Obstruction

/-! # An exactly flat target in square dimension

For `k = r + pℓ`, let `η(k) = exp(2πi r(ℓ+c)/p)`. The Fourier sum over ℓ
vanishes except at one residue r. This only requires `p ≠ 0`. For `p = 5`
and `c = 3` we then exclude exact realization up to any common rotation.
-/

@[expose] public section

namespace A36

/-- The square-length family of candidate phases in base-`p` digits. -/
noncomputable def ideal (p : ℕ) [NeZero p] (c : ZMod p) (k : ZMod (p * p)) : ℂ :=
  character ((k.val : ZMod p) * (((k.val / p : ℕ) : ZMod p) + c))

section Square

variable {p : ℕ} [NeZero p]

theorem ideal_norm (c : ZMod p) (k : ZMod (p * p)) : ‖ideal p c k‖ = 1 :=
  AddChar.norm_apply _ _

/-- Base-`p` decomposition as a bijection of finite sets. -/
private def digits : ZMod (p * p) ≃ ZMod p × ZMod p where
  toFun k := (k.val, (k.val / p : ℕ))
  invFun d := (d.1.val + p * d.2.val : ℕ)
  left_inv k := by
    have h : k.val / p < p := (Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr k.val_lt
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt h, Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv d := by
    obtain ⟨r, l⟩ := d
    have h : r.val + p * l.val < p * p := calc
      _ < p + p * l.val := Nat.add_lt_add_right r.val_lt _
      _ = p * (l.val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ l.val_lt
    simp only [ZMod.val_natCast_of_lt h]
    simp only [Nat.add_mul_div_left _ _ (NeZero.pos p),
      Nat.div_eq_of_lt r.val_lt, Nat.zero_add, Nat.cast_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]

/-- Restricting a character of the large cycle to steps of size `p`. -/
private theorem character_stride (j : ZMod (p * p)) (l : ZMod p) :
    character (j * ((p : ZMod (p * p)) * (l.val : ZMod (p * p)))) =
      character ((j.val : ZMod p) * l) := by
  have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h : j * ((p : ZMod (p * p)) * (l.val : ZMod (p * p))) = ↑(p * (j.val * l.val) : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, mul_left_comm]
  rw [h, character_natCast, Nat.cast_mul, Nat.cast_mul p p, mul_left_comm _ (p : ℂ),
    mul_div_mul_left _ _ hn, ← character_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]

private theorem ideal_summand (c : ZMod p) (j : ZMod (p * p)) (r l : ZMod p) :
    ideal p c (digits.symm (r, l)) * character (j * digits.symm (r, l)) =
      character (r * c) * character (j * (r.val : ZMod (p * p))) *
        character (l * (r + (j.val : ZMod p))) := by
  have hi : ideal p c (digits.symm (r, l)) = character (r * (l + c)) := by
    change character ((digits (digits.symm (r, l))).1 * ((digits (digits.symm (r, l))).2 + c)) = _
    rw [Equiv.apply_symm_apply]
  have hd : digits.symm (r, l) =
      ((r.val : ZMod (p * p)) + (p : ZMod (p * p)) * (l.val : ZMod (p * p))) := by
    change ((r.val + p * l.val : ℕ) : ZMod (p * p)) = _
    rw [Nat.cast_add, Nat.cast_mul]
  rw [hi, hd, mul_add, mul_add, mul_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
    AddChar.map_add_eq_mul, character_stride, mul_comm r l, mul_comm (j.val : ZMod p) l]
  ring

/-- Only the row indexed by `-j mod p` contributes to the amplitude. -/
theorem ideal_amplitude (c : ZMod p) (j : ZMod (p * p)) :
    amplitude (ideal p c) j =
      character (-(j.val : ZMod p) * c) *
        character (j * ((-(j.val : ZMod p)).val : ZMod (p * p))) / p := by
  have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [amplitude, ← Equiv.sum_comp digits.symm, Fintype.sum_prod_type]
  simp_rw [ideal_summand, ← Finset.mul_sum, sum_character, add_eq_zero_iff_eq_neg]
  rw [Finset.sum_eq_single (-(j.val : ZMod p))]
  · rw [ite_eq_left rfl, Nat.cast_mul, mul_div_mul_right _ _ hn]
  · exact fun r _ hr => by rw [ite_eq_right hr, mul_zero]
  · simp

/-- Exact flatness in every square length, for every offset. -/
theorem ideal_uniform (c : ZMod p) : Uniform (ideal p c) := by
  intro j
  rw [ideal_amplitude, norm_div, norm_mul, AddChar.norm_apply, AddChar.norm_apply, one_mul,
    Complex.norm_natCast, div_pow, one_pow, sq, Nat.cast_mul]

end Square

/-- The offset used for the 25-site candidate in the appendix. -/
noncomputable def ideal25 : ZMod 25 → ℂ := ideal 5 3

theorem ideal25_uniform : Uniform ideal25 := ideal_uniform (p := 5) 3

/-- No common rotation of this vector is realized by the walk, even at time zero. -/
theorem not_phase_ideal25 (t : ℝ) (u : ℂ) :
    ¬ ∀ k : ZMod 25, phase t k = u * ideal25 k := by
  intro he
  have h0 : ideal25 0 = 1 := (character_eq_one_iff _).mpr (by decide)
  have h5 : ideal25 5 = 1 := (character_eq_one_iff _).mpr (by decide)
  have h10 : ideal25 10 = 1 := (character_eq_one_iff _).mpr (by decide)
  by_cases ht : t = 0
  · have hu : u = 1 := by simpa [phase, ht, h0] using (he 0).symm
    have h1 : ideal25 1 = 1 := by simpa [phase, ht, hu] using (he 1).symm
    unfold ideal25 ideal at h1
    rw [character_eq_one_iff] at h1
    exact absurd h1 (by decide)
  · apply not_coincident25 ht
    rw [he, he, he, h0, h5, h10]
    exact ⟨rfl, rfl⟩

end A36
