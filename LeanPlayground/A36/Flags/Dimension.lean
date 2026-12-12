module

public import LeanPlayground.A36.ThreePrime.Fourier
public import LeanPlayground.A36.Flags.Collapse
public import LeanPlayground.A36.Flags.Capacity
public import LeanPlayground.A36.Flags.Trim
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension from a small set of Fourier observations

If deleting a collection of frequencies and their reflections leaves
slices too small for a nonzero vector, restricting the Fourier transform
to those frequencies preserves independence on an even family.
-/

@[expose] public section

namespace A36.Flags

open ThreePrime Finset Module

private theorem observations {n : ℕ} [NeZero n] (S T R : Finset (ZMod n))
    {ι : Type} [Fintype ι] (f : ι → ZMod n → ℂ) (hli : LinearIndependent ℂ f)
    (he : ∀ i j, f i (-j) = f i j)
    (hfs : ∀ i j, f i j ≠ 0 → j ∈ S)
    (hft : ∀ i j, transform (f i) j ≠ 0 → j ∈ T)
    (hz : ∀ g : ZMod n → ℂ, (∀ j, g j ≠ 0 → j ∈ S) →
      (∀ j, transform g j ≠ 0 → j ∈ T ∧ j ∉ R ∧ -j ∉ R) → g = 0) :
    Fintype.card ι ≤ R.card := by
  let v (i : ι) (j : R) := transform (f i) j.val
  have hi : LinearIndependent ℂ v := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    let g := ∑ i, c i • f i
    have ht (j : ZMod n) : transform g j = ∑ i, c i * transform (f i) j := by
      simp only [g, transform, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    have hR (j : ZMod n) (hj : j ∈ R) : transform g j = 0 := by
      rw [ht]
      simpa only [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
        congrFun hc (⟨j,hj⟩ : R)
    have hg (j : ZMod n) : g (-j) = g j := by simp only [g, Finset.sum_apply, Pi.smul_apply, he]
    apply (Fintype.linearIndependent_iff.mp hli) c
    apply hz g
    · intro j hj
      by_contra hn
      apply hj
      rw [show g = ∑ i, c i • f i from rfl, Finset.sum_apply]
      exact sum_eq_zero fun i _ => by
        rw [Pi.smul_apply, not_ne_iff.mp (mt (hfs i j) hn), smul_zero]
    · intro j hj
      refine ⟨?_, fun h => hj (hR _ h), fun h =>
        hj ((transform_even hg j).symm.trans (hR _ h))⟩
      by_contra hn
      apply hj
      rw [ht]
      exact sum_eq_zero fun i _ => by rw [not_ne_iff.mp (mt (hft i j) hn), mul_zero]
  simpa only [finrank_pi, Fintype.card_coe] using hi.fintype_card_le_finrank

/-- The dimension of an even family with small spatial support in each
prime fiber is bounded by the total excess of the Fourier slices above
the collapse threshold, with at most one extra central observation. -/
theorem dimension {m d p : ℕ} [NeZero m] [NeZero p] [NeZero (d*p)] [NeZero (m*(d*p))]
    [Fact p.Prime] (hm : Odd m) (hp : Odd p) (hd : ∃ k : ℕ, d = p ^ k) (hc : m.Coprime (d*p))
    (S T : Finset (ZMod (m*(d*p)))) (ht : ∀ j, -j ∈ T ↔ j ∈ T)
    (hs : ∀ a : ZMod (m*(d*p)), 2 * #{j : ZMod p | a + ↑(m*d) * ↑j.val ∈ S} ≤ p)
    {ι : Type} [Fintype ι] (f : ι → ZMod (m*(d*p)) → ℂ) (hli : LinearIndependent ℂ f)
    (he : ∀ i j, f i (-j) = f i j) (hfs : ∀ i j, f i j ≠ 0 → j ∈ S)
    (hft : ∀ i j, transform (f i) j ≠ 0 → j ∈ T) :
    2 * Fintype.card ι ≤ (∑ l, (slice hc T l - d*(p+1)/2)) +
      (if d*(p+1)/2 < slice hc T 0 then 1 else 0) := by
  have hd' : Odd d := by obtain ⟨k,hk⟩ := hd; rw [hk]; exact hp.pow
  obtain ⟨R,hR,hcard⟩ := trim hm (hd'.mul hp) hc T ht (d*(p+1)/2)
  refine (Nat.mul_le_mul_left 2 (observations S T R f hli he hfs hft ?_)).trans hcard
  intro g hg hg'
  refine collapse hp hd hc g ?_ ?_
  · intro a
    refine (Nat.mul_le_mul_left 2 (card_le_card ?_)).trans (hs a)
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _, hg _ (mem_filter.mp hj).2⟩
  · intro l
    rw [Nat.mul_comm 2, ← Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    exact (card_le_card fun j hj =>
      mem_filter.mpr ⟨mem_univ _, hg' _ (mem_filter.mp hj).2⟩).trans (hR l)

end A36.Flags
