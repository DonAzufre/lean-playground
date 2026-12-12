module

public import LeanPlayground.A36.ThreePrime.Fourier
public import LeanPlayground.A36.AllLevels

/-! # The zero frequency on odd cycles

A symmetric vector on an odd cycle has only one unpaired coordinate. Thus the
parity of each valuation threshold count determines whether that coordinate
lies below the threshold. For a flat vector all such counts are preserved by
the Fourier transform, forcing algebraicity of the ratio at zero.
-/

@[expose] public section

namespace A36

open Finset ThreePrime IsLocalRing

variable {n : ℕ} [NeZero n]

/-- Every nonzero index occurs in a pair, so only zero contributes to parity. -/
theorem symmetric_filter_parity (hn : Odd n) (P : ZMod n → Prop) [DecidablePred P]
    (hs : ∀ i, P (-i) ↔ P i) :
    ((#{i | P i} : ℕ) : ZMod 2) = if P 0 then 1 else 0 := by
  have h : ∑ i ∈ (univ : Finset (ZMod n)).erase 0, (if P i then 1 else 0 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun i _ => -i) ?_ ?_ ?_ (fun i _ => neg_neg i)
    · intro i _
      simp only [hs]
      split <;> decide
    · intro i hi _ he
      have hne := (mem_erase.mp hi).1
      have he' := ((ZMod.neg_eq_self_iff i).mp he).resolve_left hne
      have := Nat.odd_iff.mp hn
      omega
    · intro i hi
      simpa using hi
  rw [card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod n)), h, zero_add]

/-- A symmetric flat phase vector on any odd cycle has an algebraic zero-mode ratio. -/
theorem algebraic_zero_ratio (hn : Odd n) (z : ZMod n → ℂ)
    (hz : ∀ i, ‖z i‖ = 1) (hs : ∀ i, z (-i) = z i) (hu : Uniform z) :
    IsAlgebraic ℚ (transform z 0 / z 0) := by
  by_contra h
  obtain ⟨V, hc, hlt⟩ := Balance.specializeZero h
  have hz' (i : ZMod n) : z i ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  rw [Valuation.map_div, div_lt_one₀ (V.valuation.pos_iff.mpr (hz' 0))] at hlt
  have hroot (i j : ZMod n) : character (i * j) ^ n = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  obtain ⟨hw, hp⟩ := pairing z hz hu
  have he := Balance.allLevels V z hz' (fun i j => character (i * j))
    n (NeZero.pos n) hroot hw hp (transform z 0)
  have ht : #{i | V.valuation (z i) ≤ V.valuation (transform z 0)} =
      #{i | V.valuation (transform z i) ≤ V.valuation (transform z 0)} := by
    simpa only [transform, mul_comm (z _)] using he
  have heq := congrArg (fun k : ℕ => (k : ZMod 2)) ht
  rw [symmetric_filter_parity hn _ (fun i => by rw [hs i]),
    symmetric_filter_parity hn _ (fun i => by rw [transform_even hs i]),
    ite_eq_right hlt.not_ge, ite_eq_left le_rfl] at heq
  exact zero_ne_one heq

end A36
