module

public import LeanPlayground.A36.PrimePower.Levels
public import LeanPlayground.A36.ThreePrime.Fourier
public import LeanPlayground.A36.Spectrum
public import LeanPlayground.A36.Weight
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Choosing the sparser of the two extreme levels

Replace time by its negative when necessary. Then the product of the
lowest and highest valuations is at least one. In any progression with
phase product one at most half of the positions can lie at the top.
-/

@[expose] public section

namespace A36.ThreePrime

open Finset IsLocalRing

variable {n : ℕ} [NeZero n]

theorem orient (V : ValuationSubring ℂ) (t : ℝ) (hu : Uniform (phase (n := n) t))
    (i : ZMod n) (hi : V.valuation (phase t i) < 1) (hn : 1 < n) :
    ∃ (s : ℝ) (a b : ZMod n), Uniform (phase (n := n) s) ∧
      (∀ j : ZMod n, V.valuation (phase s a) ≤ V.valuation (phase s j)) ∧
      (∀ j : ZMod n, V.valuation (phase s j) ≤ V.valuation (phase s b)) ∧
      V.valuation (phase s a) < V.valuation (phase s b) ∧
      1 ≤ V.valuation (phase s a) * V.valuation (phase s b) := by
  have h1 : (1 : ZMod n) ≠ 0 := by
    simpa only [Nat.cast_one] using
      (mt (ZMod.natCast_eq_zero_iff 1 n).mp (Nat.not_dvd_of_pos_of_lt Nat.one_pos hn))
  obtain ⟨a, b, ha, hb, hlt⟩ :=
    PrimePower.distinct_levels V _ hi (NeZero.ne n) _
      (phase_prod t 0 1 n h1 (by rw [ZMod.natCast_self, zero_mul]))
  rcases le_total 1 (V.valuation (phase t a) * V.valuation (phase t b)) with h|h
  · exact ⟨t, a, b, hu, ha, hb, hlt, h⟩
  have hneg (j : ZMod n) : phase (-t) j = (phase t j)⁻¹ := by
    simp [phase, neg_mul, Complex.exp_neg]
  have hv (j : ZMod n) := V.valuation.pos_iff.mpr (phase_ne_zero t j)
  refine ⟨-t, b, a, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show phase (n := n) (-t) = fun j => (phase t j)⁻¹ from funext hneg]
    exact uniform_inv _ (norm_phase t) hu
  · intro j
    rw [hneg, hneg, Valuation.map_inv, Valuation.map_inv]
    exact (inv_le_inv₀ (hv _) (hv _)).mpr (hb j)
  · intro j
    rw [hneg, hneg, Valuation.map_inv, Valuation.map_inv]
    exact (inv_le_inv₀ (hv _) (hv _)).mpr (ha j)
  · rw [hneg, hneg, Valuation.map_inv, Valuation.map_inv]
    exact (inv_lt_inv₀ (hv _) (hv _)).mpr hlt
  · rw [hneg, hneg, Valuation.map_inv, Valuation.map_inv, ← mul_inv_rev]
    exact (one_le_inv₀ (mul_pos (hv _) (hv _))).mpr h

private theorem half {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {ι : Type*} [Fintype ι] (v : ι → Γ) {L M : Γ}
    (hL : 0 < L) (hlt : L < M) (hprod : 1 ≤ L * M)
    (hmin : ∀ i, L ≤ v i) (hv : ∏ i, v i = 1) :
    2 * #{i | v i = M} ≤ Fintype.card ι := by
  let R := M / L
  have hR : 1 < R := (one_lt_div₀ hL).mpr hlt
  have hcount : R ^ #{i | v i = M} ≤ 1 / L ^ Fintype.card ι := by
    calc
      _ = ∏ i, if v i = M then R else 1 := by rw [← prod_filter, prod_const]
      _ ≤ ∏ i, v i / L := by
        apply prod_le_prod₀ (fun _ _ => zero_le)
        intro i _
        split
        · rename_i he
          rw [he]
        · exact (one_le_div₀ hL).mpr (hmin i)
      _ = _ := by rw [prod_div_distrib, hv, prod_const, card_univ]
  apply (pow_le_pow_iff_right₀ hR).mp
  rw [Nat.mul_comm, pow_mul]
  refine (pow_le_pow_left₀ zero_le hcount 2).trans ?_
  have hb : (1 / L) ^ 2 ≤ R := by
    rw [sq, ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ hL).mpr (by rwa [mul_comm])) hL.le
  rw [← one_pow (Fintype.card ι) (M := Γ), ← div_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ zero_le hb _

omit [NeZero n] in
theorem thin {ι : Type*} [Fintype ι] (V : ValuationSubring ℂ) (z : ZMod n → ℂ)
    (a b : ZMod n) (ha : ∀ j, V.valuation (z a) ≤ V.valuation (z j))
    (hlt : V.valuation (z a) < V.valuation (z b))
    (hprod : 1 ≤ V.valuation (z a) * V.valuation (z b))
    (hza : z a ≠ 0) (f : ZMod n → ResidueField V)
    (hf : ∀ j, f j ≠ 0 ↔ V.valuation (z j) = V.valuation (z b))
    (e : ι → ZMod n) (he : ∏ i, z (e i) = 1) :
    2 * weight (fun i => f (e i)) ≤ Fintype.card ι := by
  have h := half (fun i => V.valuation (z (e i))) (V.valuation.pos_iff.mpr hza) hlt hprod
    (fun i => ha (e i)) (by rw [← map_prod, he, map_one])
  simpa only [weight, hf] using h

end A36.ThreePrime
