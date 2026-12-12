module

public import LeanPlayground.A36.ThreePrime.Fourier
public import LeanPlayground.A36.ThreePrime.Collapse
public import LeanPlayground.A36.ThreePrime.Rescale
public import LeanPlayground.A36.ThreePrime.Rows

/-!
# Sharp additive uncertainty in prime order

Normalize the vector at a valuation of residue characteristic `p`. Every
vanishing Fourier coefficient contributes a factor at one after reduction.
The sparse polynomial bound controls this multiplicity by the number of
surviving coordinates minus one.
-/

@[expose] public section

namespace A36.Flags

open ThreePrime IsLocalRing

/-- The prime order uncertainty inequality for any primitive Fourier root
over a field of characteristic zero. -/
theorem prime_uncertainty_root {K : Type*} [Field K] [CharZero K]
    {p : ℕ} [NeZero p] (hp : Nat.Prime p) (w : K) (hw : IsPrimitiveRoot w p)
    (f : ZMod p → K) (hf : f ≠ 0) :
    p < weight f + weight (fun i : ZMod p => ∑ j, f j * w ^ (i.val * j.val)) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨V, c, g, hchar, hc, hg, ⟨r, i, hi⟩, hs⟩ :=
    rescale_grid p (fun _ : ZMod 1 => f) ⟨0, Function.ne_iff.mp hf⟩
  have hV (j) : V.valuation (g r j : K) ≤ 1 :=
    (V.valuation_le_one_iff _).mpr (g r j).property
  have hdiv := collapse V w hw (fun j => (g r j : K)) hV
  have hrow := row_weight ⟨i, hi⟩ hdiv
  refine hrow.trans (Nat.add_le_add (weight_le_of_support (hs r)) (weight_le_of_support ?_))
  intro k hk
  simp_rw [hg, mul_assoc c, ← Finset.mul_sum] at hk
  exact (mul_ne_zero_iff.mp hk).2

/-- Chebotarev's additive uncertainty principle for the cycle transform. -/
theorem prime_uncertainty {p : ℕ} [NeZero p] (hp : Nat.Prime p)
    (f : ZMod p → ℂ) (hf : f ≠ 0) :
    p < weight f + weight (transform f) := by
  let w := character (1 : ZMod p)
  have hpow (k : ℕ) : w ^ k = 1 ↔ p ∣ k := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, character_eq_one_iff,
      ZMod.natCast_eq_zero_iff]
  have hw : IsPrimitiveRoot w p :=
    ⟨(hpow p).mpr (dvd_refl p), fun k => (hpow k).mp⟩
  have he (i j : ZMod p) : w ^ (i.val * j.val) = character (i * j) := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  unfold transform
  simpa only [he] using prime_uncertainty_root hp w hw f hf

end A36.Flags
