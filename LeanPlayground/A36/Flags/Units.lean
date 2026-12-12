module

public import LeanPlayground.A36.ThreePrime.Fourier

/-!
# Fourier support on the units

A nonunit frequency has a nonzero annihilator. Translations by multiples
of that annihilator preserve this Fourier coefficient, while their sum
vanishes by the coset sum hypothesis.
-/

@[expose] public section

namespace A36.Flags

open Finset ThreePrime

/-- Vanishing sums along nontrivial cyclic subgroups and their translates
force every frequency in the Fourier support to be a unit. -/
theorem support_units {n : ℕ} [NeZero n] (f : ZMod n → ℂ)
    (h : ∀ a b : ZMod n, ∀ p : ℕ, b ≠ 0 → (p : ZMod n) * b = 0 →
      ∑ j ∈ range p, f (a + (j : ZMod n) * b) = 0) :
    ∀ k : ZMod n, ¬ IsUnit k → transform f k = 0 := by
  intro k hk
  rw [isUnit_iff_mem_nonZeroDivisors_of_finite] at hk
  obtain ⟨b, hkb, hb⟩ := notMem_nonZeroDivisors_iff_left.mp hk
  have shift (j : ℕ) : (∑ a, f (a + (j : ZMod n) * b) * character (k * a)) =
      transform f k := by
    refine Fintype.sum_equiv (Equiv.addRight ((j : ZMod n) * b)) _ _ fun a => ?_
    change _ = f (a + (j : ZMod n) * b) * character (k * (a + (j : ZMod n) * b))
    rw [mul_add, mul_left_comm k, hkb, mul_zero, add_zero]
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  apply (mul_eq_zero.mp (show (n : ℂ) * transform f k = 0 from ?_)).resolve_left hn
  calc
    _ = ∑ _j ∈ range n, transform f k := by simp
    _ = ∑ j ∈ range n, ∑ a, f (a + (j : ZMod n) * b) * character (k * a) :=
      sum_congr rfl fun j _ => (shift j).symm
    _ = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun a _ => ?_
      rw [← sum_mul, h a b n hb (by rw [ZMod.natCast_self, zero_mul]), zero_mul]

end A36.Flags
