module

public import LeanPlayground.A36.ThreePrime.Blocks
public import LeanPlayground.A36.ThreePrime.Collapse
public import LeanPlayground.A36.ThreePrime.Count
public import LeanPlayground.A36.ThreePrime.Rows
public import LeanPlayground.A36.ThreePrime.Rescale

/-!
# Transfer the Fourier support obstruction to characteristic zero

Scale the array by one common nonzero scalar before reducing. This leaves the
frequency support unchanged over the original field. The reduced array keeps
at least one nonzero entry and inherits both sparsity bounds.
-/

@[expose] public section

namespace A36.ThreePrime

open Finset IsLocalRing Polynomial PrimePower

variable {K : Type*} [Field K] {p d : ℕ} [NeZero (d * p)] [Fact p.Prime]

/-- Apply the prime-power collapse to a single Fourier mode of the rows. -/
theorem transfer_mode {n : ℕ} [NeZero n] (hd : ∃ k : ℕ, d = p ^ k)
    (V : ValuationSubring K) [CharP (ResidueField V) p]
    (w : V) (u : K) (hu : IsPrimitiveRoot u (d * p))
    (F : ZMod n → ZMod (d * p) → K) (f : ZMod n → ZMod (d * p) → V)
    (c : K) (hc : c ≠ 0) (hf : ∀ r j, (f r j : K) = c * F r j)
    (l : ZMod n) (m : ℕ)
    (hfreq : weight (fun i : ZMod (d * p) => ∑ j : ZMod (d * p),
      (∑ r : ZMod n, F r j * (w : K) ^ (l.val * r.val)) * u ^ (i.val * j.val)) = m) :
    (X - 1) ^ (d * p - m) ∣ poly (fun j => ∑ r : ZMod n,
      residue V (f r j) * residue V w ^ (l.val * r.val)) := by
  let g (j : ZMod (d * p)) := ∑ r : ZMod n, f r j * w ^ (l.val * r.val)
  have hg (j) : V.valuation (V.subtype (g j)) ≤ 1 :=
    (V.valuation_le_one_iff _).mpr (g j).property
  have he (j) : V.subtype (g j) = c *
      ∑ r : ZMod n, F r j * (w : K) ^ (l.val * r.val) := by
    unfold g
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, ← mul_assoc, ← hf]
    rfl
  have hweight : weight (fun i : ZMod (d * p) => ∑ j : ZMod (d * p),
      V.subtype (g j) * u ^ (i.val * j.val)) = m := by
    rw [← hfreq]
    simp_rw [he, mul_assoc c, ← Finset.mul_sum]
    classical
    unfold weight
    apply congrArg Finset.card
    exact Finset.filter_congr fun i _ => not_congr (mul_eq_zero.trans (or_iff_right hc))
  have hred (j) : reduce V (V.subtype (g j)) (hg j) =
      ∑ r : ZMod n, residue V (f r j) * residue V w ^ (l.val * r.val) := by
    change residue V (g j) = _
    simp only [g, map_sum, map_mul, map_pow]
  have h := collapsePower hd V u hu (fun j => V.subtype (g j)) hg
  simpa only [hweight, hred] using h

/-- Three symmetric Fourier slices with total size at most `d * p` cannot
come from a nonempty array that is at most half full along every prime-order line. -/
theorem transfer [CharZero K] [NeZero p] (hp : 3 < p) (hd : ∃ k : ℕ, d = p ^ k)
    (w u : K) (hw : IsPrimitiveRoot w 3) (hu : IsPrimitiveRoot u (d * p))
    (F : ZMod 3 → ZMod (d * p) → K) (hpos : ∃ r j, F r j ≠ 0)
    (hrow : ∀ r (s : ℕ), s < d → 2 * weight (fun i : ZMod p => F r ↑(s + d * i.val)) ≤ p)
    (hcol : ∀ r s j, F r j ≠ 0 → F s j ≠ 0 → r = s)
    (a b : ℕ) (hsize : a + 2 * b ≤ d * p)
    (hfreq : ∀ l : ZMod 3, weight (fun i : ZMod (d * p) => ∑ j : ZMod (d * p),
      (∑ r : ZMod 3, F r j * w ^ (l.val * r.val)) * u ^ (i.val * j.val)) =
      if l = 0 then a else b) : False := by
  obtain ⟨V, c, f, hchar, hc, hf, hpos', hsupp⟩ := rescale p F hpos
  let W : V := ⟨w, root_mem V (by decide : 0 < 3) hw.pow_eq_one⟩
  have hW : IsPrimitiveRoot (residue V W) 3 :=
    primitive_reduce (p := p) V (Nat.not_dvd_of_pos_of_lt (by decide) hp) W hw
  let R := fun r j => residue V (f r j)
  obtain ⟨s, hs, hspos⟩ := nonempty_block R hpos'
  have hdpos := (Nat.zero_le s).trans_lt hs
  let B := fun r (i : ZMod p) => R r ↑(s + d * i.val)
  -- Fix one nonempty block. Divisibility on the full row passes to this block
  -- with the exponent divided by d, rounding down.
  have hm (l : ZMod 3) :
      (X - 1) ^ (p - if l = 0 then (a + d - 1) / d else (b + d - 1) / d) ∣
        poly (fun j => ∑ r : ZMod 3, B r j * residue V W ^ (l.val * r.val)) := by
    have h := transfer_mode hd V W u hu F f c hc hf l _ (hfreq l)
    have hb := block_dvd hd _ h s hs
    by_cases hl : l = 0
    · rw [ite_eq_left hl, round_sub hdpos]
      simpa only [ite_eq_left hl] using hb
    · rw [ite_eq_right hl, round_sub hdpos]
      simpa only [ite_eq_right hl] using hb
  obtain ⟨hr, hdiff⟩ := rows hp (residue V W) hW B _ _ hm
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  refine count B _ _ hodd hspos ?_ ?_ (round_size hdpos hsize) hr hdiff
  · intro r
    exact (Nat.mul_le_mul_left 2 (weight_le_of_support
      (fun i : ZMod p => hsupp r ↑(s + d * i.val)))).trans (hrow r s hs)
  · exact fun r r' i h₁ h₂ => hcol r r' _ (hsupp r _ h₁) (hsupp r' _ h₂)

end A36.ThreePrime
