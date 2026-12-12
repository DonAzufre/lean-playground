module

public import LeanPlayground.A36.PrimePower.Extrema
public import LeanPlayground.A36.PrimePower.Levels
public import LeanPlayground.A36.PrimePower.Sparse
public import LeanPlayground.A36.PrimePower.Support

/-!
# Algebraicity on prime-power cycles

Write the length as `d * p`, with `d` a power of the prime `p`. In residue
characteristic `p`, the cyclic modulus becomes a power of a single linear
factor. Its multiplicity is too large for the two extreme-level supports.
-/

@[expose] public section

namespace A36.PrimePower

open Finset

/-- This statement concerns the algebraic constraints alone. No unit-norm
hypothesis, real time parameter or transcendence theorem is needed. -/
theorem algebraic {K : Type*} [Field K] [CharZero K] {d p : ℕ}
    [Fact p.Prime] [NeZero (d * p)] (hd : ∃ k : ℕ, d = p ^ k)
    (z : ZMod (d * p) → K) (hz : ∀ j, z j ≠ 0) (hs : ∀ j, z (-j) = z j)
    (hprod : ∀ r < d, ∏ j ∈ range p, z (↑(r + j * d)) = 1)
    (hc : ∀ r, r ≠ 0 → ∑ j, z (j + r) / z j = 0) (i : ZMod (d * p)) :
    IsAlgebraic ℚ (z i) := by
  classical
  by_contra h
  obtain ⟨V, hchar, hi⟩ := specialize (p := p) (x := z i) h
  have hp : p.Prime := Fact.out
  have hdpos : 0 < d := by
    obtain ⟨k, hk⟩ := hd
    rw [hk]
    exact pow_pos hp.pos k
  obtain ⟨a, b, ha, hb, hlt⟩ :=
    distinct_levels V z hi hp.ne_zero (fun j => ↑(0 + j * d)) (hprod 0 hdpos)
  obtain ⟨f, g, hf, hg, _, _, hconv⟩ := normalize V z hz hs hc a b ha hb hlt
  obtain ⟨m, hm, hhigh, hlow⟩ := extrema (d := d) (p := p) (fun j => V.valuation (z j))
    (fun j => (V.valuation.pos_iff.mpr (hz j)).ne') _ _ hlt ha hb (by
      intro r hr
      rw [← map_prod, hprod r hr, map_one])
  have hf' : poly f ≠ 0 := poly_ne_zero ((hf b).mpr rfl)
  have hg' : poly g ≠ 0 := poly_ne_zero ((hg a).mpr rfl)
  exact sparse_product_not_dvd hd (Nat.add_sub_of_le hm).le hf' hg'
    (natDegree_poly_lt f) (natDegree_poly_lt g)
    (support_bound f m (by simpa only [hf] using hhigh))
    (support_bound g (p - m) (by simpa only [hg] using hlow))
    (dvd_poly_mul f g hconv)

end A36.PrimePower
