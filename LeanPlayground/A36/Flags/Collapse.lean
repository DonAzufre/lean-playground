module

public import LeanPlayground.A36.ThreePrime.Fourier
public import LeanPlayground.A36.ThreePrime.Grid
public import LeanPlayground.A36.ThreePrime.Transfer
import Mathlib.Tactic.Ring

/-!
# A prime-power obstruction to uniformly small Fourier slices

Reduce a nonzero array at a prime dividing the cycle length. If each
Fourier slice is small, the reduced modes share a large power of `X - 1`.
The complementary order is invertible in the residue field, so Fourier
inversion gives the same divisibility for every row. Restricting to a
nonempty prime-order block contradicts sparsity there.
-/

@[expose] public section

namespace A36.Flags

open Finset IsLocalRing Polynomial PrimePower ThreePrime

variable {m d p : ℕ}

private theorem exponent (hp : Odd p) {b : ℕ} (hb : 2*b ≤ d*(p+1)) :
    d*(p/2) ≤ d*p-b := by
  have hp' : p = 2*(p/2)+1 := by have := Nat.odd_iff.mp hp; omega
  rw [Nat.mul_add, Nat.mul_one] at hb
  have he : d*p = 2*(d*(p/2)) + d := by
    conv_lhs => rw [hp']
    ring
  omega

variable [NeZero m] [NeZero p] [NeZero (d*p)]

private theorem block_sparse (hc : m.Coprime (d*p)) (f : ZMod (m*(d*p)) → ℂ)
    (hf : ∀ a, 2 * weight (fun j : ZMod p => f (a + ↑(m*d) * ↑j.val)) ≤ p)
    (r : ZMod m) (s : ℕ) (hs : s < d) :
    2 * weight (fun j : ZMod p => f (grid hc (r, ↑(s+d*j.val : ℕ)))) ≤ p := by
  let a : ZMod (m*(d*p)) := ↑(d*p*r.val + m*s : ℕ)
  have he (j : ZMod p) : grid hc (r, ↑(s+d*j.val : ℕ)) = a + ↑(m*d) * ↑j.val := by
    have h : s + d * j.val < d * p := calc
      _ < d + d * j.val := Nat.add_lt_add_right hs _
      _ = d * (j.val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ j.val_lt
    simp only [grid_apply, a, ZMod.val_natCast_of_lt h]
    push_cast
    ring
  simp_rw [he]
  exact hf a

variable [Fact p.Prime]

/-- A nonzero vector sparse on every order-`p` line has a Fourier slice
with more than `d * (p+1) / 2` nonzero entries. -/
theorem collapse (hp : Odd p) (hd : ∃ k : ℕ, d = p ^ k) (hcop : m.Coprime (d*p))
    (f : ZMod (m*(d*p)) → ℂ)
    (hf : ∀ a, 2 * weight (fun j : ZMod p => f (a + ↑(m*d) * ↑j.val)) ≤ p)
    (hF : ∀ l : ZMod m, 2 * weight (fun j : ZMod (d*p) =>
      transform f (grid hcop (l,j))) ≤ d*(p+1)) : f = 0 := by
  by_contra hne
  let F := fun r j => f (grid hcop (r,j))
  have hpos : ∃ r j, F r j ≠ 0 := by
    by_contra! h
    apply hne
    funext i
    obtain ⟨⟨r,j⟩, rfl⟩ := (grid hcop).surjective i
    exact h r j
  obtain ⟨w, u, hw, hu, hwu⟩ := grid_character hcop
  obtain ⟨V, c, g, hchar, hc, hg, ⟨r,j,hrj⟩, hsupp⟩ := rescale_grid p F hpos
  have hpm : ¬ p ∣ m := by
    have hmp := hcop.of_dvd_right (dvd_mul_left p d)
    exact fun he => (Fact.out : p.Prime).ne_one (hmp.symm.eq_one_of_dvd he)
  let W : V := ⟨w, root_mem V (NeZero.pos m) hw.pow_eq_one⟩
  have hW : IsPrimitiveRoot (residue V W) m := primitive_reduce (p := p) V hpm W hw
  let R := fun r j => residue V (g r j)
  have mode (l : ZMod m) :
      (X - 1) ^ (d*(p/2)) ∣ poly (fun j => ∑ a : ZMod m,
        R a j * residue V W ^ (l.val * a.val)) := by
    refine (pow_dvd_pow _ (exponent hp (hF l))).trans
      (transfer_mode hd V W u hu F g c hc hg l _ ?_)
    apply congrArg weight
    funext i
    rw [transform, ← Equiv.sum_comp (grid hcop), Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [hwu, mul_assoc]
  have hrow : (X - 1) ^ (d*(p/2)) ∣ poly (R r) := by
    have hm : (m : ResidueField V) ≠ 0 := mt (CharP.cast_eq_zero_iff _ p m).mp hpm
    have hunit : IsUnit (C (m : ResidueField V)) := (isUnit_iff_ne_zero.mpr hm).map C
    apply hunit.dvd_mul_left.mp
    rw [← invert_modes hW R r]
    exact dvd_sum fun l _ => dvd_mul_of_dvd_right (mode l) _
  have hdpos : 0 < d := Nat.pos_of_mul_pos_right (NeZero.pos (d*p))
  let s := j.val % d
  have hs : s < d := Nat.mod_lt _ hdpos
  let B := fun i : ZMod p => R r ↑(s+d*i.val)
  have hn : ∃ i, B i ≠ 0 := by
    have hlt : j.val / d < p := (Nat.div_lt_iff_lt_mul hdpos).mpr
      (by rw [Nat.mul_comm p d]; exact j.val_lt)
    refine ⟨↑(j.val / d), ?_⟩
    simpa only [B, R, s, ZMod.val_natCast_of_lt hlt, Nat.mod_add_div, ZMod.natCast_zmod_val]
      using hrj
  have hdiv : (X - 1) ^ (p - (p+1)/2) ∣ poly B := by
    have h := block_dvd hd (R r) hrow s hs
    rw [Nat.mul_div_cancel_left _ hdpos] at h
    rw [show p - (p+1)/2 = p/2 by omega]
    exact h
  have hsmall : 2 * weight B ≤ p :=
    (Nat.mul_le_mul_left 2 (weight_le_of_support
      (fun i : ZMod p => hsupp r ↑(s+d*i.val)))).trans (block_sparse hcop f hf r s hs)
  have := row_weight hn hdiv
  omega

end A36.Flags
