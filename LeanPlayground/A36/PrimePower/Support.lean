module

public import LeanPlayground.A36.PrimePower.Convolution
public import Mathlib.Algebra.Polynomial.Degree.Support

/-!
# From row counts to polynomial support

Within a fixed residue class, division by the step `d` recovers the
position in the row. In particular this map is injective on that class.
-/

@[expose] public section

namespace A36.PrimePower

open Finset Polynomial

variable {K : Type*} [CommRing K]

theorem poly_ne_zero {n : ℕ} [NeZero n] {f : ZMod n → K} {i : ZMod n}
    (hi : f i ≠ 0) : poly f ≠ 0 := by
  intro h
  apply hi
  rw [← coeff_poly f i, h, coeff_zero]

/-- A uniform upper bound for the number of nonzero entries in each row
passes to the support of the corresponding cyclic polynomial. -/
theorem support_bound [DecidableEq K] {d p : ℕ} [NeZero (d * p)]
    (f : ZMod (d * p) → K) (m : ℕ)
    (h : ∀ r < d, #{j ∈ range p | f (↑(r + j * d)) ≠ 0} ≤ m) :
    ∀ r < d, ((poly f).support.filter fun i => i % d = r).card ≤ m := by
  intro r hr
  have hd : 0 < d := (Nat.zero_le r).trans_lt hr
  have recover (i : ℕ) (hi : i % d = r) : r + i / d * d = i := by
    rw [← hi, Nat.mul_comm, Nat.mod_add_div]
  refine le_trans ?_ (h r hr)
  refine card_le_card_of_injOn (fun i => i / d) ?_ ?_
  · intro i hi
    obtain ⟨hmem, hmod⟩ := mem_filter.mp hi
    have hib := (le_natDegree_of_mem_supp i hmem).trans_lt (natDegree_poly_lt f)
    refine mem_filter.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr ?_), ?_⟩
    · rwa [Nat.mul_comm]
    · rw [recover i hmod, ← coeff_poly f (↑i), ZMod.val_natCast_of_lt hib]
      exact mem_support_iff.mp hmem
  · intro i hi j hj he
    exact (recover i (mem_filter.mp hi).2).symm.trans
      ((congrArg (fun t => r + t * d) he).trans (recover j (mem_filter.mp hj).2))

end A36.PrimePower
