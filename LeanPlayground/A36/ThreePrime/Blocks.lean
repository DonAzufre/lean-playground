module

public import LeanPlayground.A36.ThreePrime.Collapse
public import LeanPlayground.A36.PrimePower.Sparse

/-!
# Splitting a prime-power Fourier mode into blocks of length `p`

Write the order as `d * p`. For each residue class modulo `d` the
multiplicity at one survives after division by `d`, rounded down.
This permits the row estimates in prime order to be used on every block.
-/

@[expose] public section

namespace A36.ThreePrime

open Polynomial IsLocalRing PrimePower

variable {K : Type*} [Field K] {p d : ℕ} [Fact p.Prime] [NeZero (d * p)]

/-- Collapse all `d * p` roots of unity at a place of residue characteristic `p`. -/
theorem collapsePower (hd : ∃ k : ℕ, d = p ^ k)
    (V : ValuationSubring K) [CharP (ResidueField V) p]
    (ζ : K) (hζ : IsPrimitiveRoot ζ (d * p))
    (g : ZMod (d * p) → K) (hg : ∀ j, V.valuation (g j) ≤ 1) :
    (X - 1) ^ (d * p - weight (fun i : ZMod (d * p) => ∑ j, g j * ζ ^ (i.val * j.val))) ∣
      poly (fun j => reduce V (g j) (hg j)) := by
  obtain ⟨k, h⟩ := hd
  exact collapse_of_power V ⟨k + 1, by rw [h, pow_succ]⟩ ζ hζ g hg

private theorem row_poly (g : ZMod (d * p) → K) (r : ℕ) (hr : r < d) :
    row d r (poly g) = poly (fun i : ZMod p => g ↑(r + d * i.val)) := by
  have hd : 0 < d := Nat.zero_lt_of_lt hr
  ext j
  rw [coeff_row hd]
  by_cases hj : j < p
  · have hlt : r + d * j < d * p := calc
      _ < d * (j + 1) := by rw [Nat.mul_succ, Nat.add_comm]; exact Nat.add_lt_add_left hr _
      _ ≤ d * p := Nat.mul_le_mul_left d hj
    rw [← ZMod.val_natCast_of_lt hlt, coeff_poly, ← ZMod.val_natCast_of_lt hj, coeff_poly]
  · have hle : d * p ≤ r + d * j :=
      (Nat.mul_le_mul_left d (not_lt.mp hj)).trans (Nat.le_add_left _ _)
    rw [coeff_eq_zero_of_natDegree_lt ((natDegree_poly_lt _).trans_le hle),
      coeff_eq_zero_of_natDegree_lt ((natDegree_poly_lt _).trans_le (not_lt.mp hj))]

/-- A multiple of `(X - 1)^k` is a multiple of `(X^d - 1)^(k/d)`.
Extraction of one residue class changes `X^d - 1` into `X - 1`. -/
theorem block_dvd [CharP K p] (hd : ∃ k : ℕ, d = p ^ k)
    (g : ZMod (d * p) → K) {k : ℕ} (hk : (X - 1) ^ k ∣ poly g)
    (r : ℕ) (hr : r < d) :
    (X - 1) ^ (k / d) ∣ poly (fun i : ZMod p => g ↑(r + d * i.val)) := by
  rw [← row_poly g r hr]
  apply row_dvd (Nat.zero_lt_of_lt hr) hr
  have hs : (X - 1 : K[X]) ^ d = X ^ d - 1 := by
    obtain ⟨a, h⟩ := hd
    rw [h, sub_pow_char_pow, one_pow]
  rw [← hs, ← pow_mul]
  exact (pow_dvd_pow _ (Nat.mul_div_le k d)).trans hk

end A36.ThreePrime
