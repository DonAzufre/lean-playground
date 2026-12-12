module

public import LeanPlayground.A36.Cycle65.Even
public import LeanPlayground.A36.Cycle65.EvenReduction

/-! # Only the odd part survives on the five-by-thirteen grid

The even part of a Fourier slice has support bounded by the union of
that slice and its reflection. After the separate reduction of the
column sums, every opposite pair of occupied entries must add to zero.
-/

@[expose] public section

namespace A36.Cycle65

open Finset
open scoped Classical

variable {K : Type*} [Field K]

private theorem reflect_support (u : K) (hu : IsPrimitiveRoot u 13) (p : ZMod 13 → K) :
    weight (fun i : ZMod 13 => ∑ j : ZMod 13, 2 * (p j + p (-j)) * u ^ (i.val * j.val)) ≤
      2 * weight (fun i : ZMod 13 => ∑ j : ZMod 13, p j * u ^ (i.val * j.val)) := by
  let f (i : ZMod 13) := ∑ j : ZMod 13, p j * u ^ (i.val * j.val)
  have hp (i j : ZMod 13) : u ^ (i.val * j.val) = u ^ (i * j).val := by
    have hmod (k : ℕ) : u ^ (k % 13) = u ^ k := by rw [hu.eq_orderOf, pow_mod_orderOf]
    rw [ZMod.val_mul, hmod]
  have hrev (i : ZMod 13) :
      ∑ j : ZMod 13, 2 * (p j + p (-j)) * u ^ (i.val * j.val) = 2 * (f i + f (-i)) := by
    simp_rw [mul_assoc (2 : K), ← Finset.mul_sum, add_mul, sum_add_distrib]
    unfold f
    congr 2
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun j => ?_
    rw [Equiv.neg_apply, hp, hp, neg_mul_neg]
  let S : Finset (ZMod 13) := {i | f i ≠ 0}
  have hcard : #(S ∪ S.image Neg.neg) ≤ 2 * #S := by
    refine (card_union_le _ _).trans ?_
    rw [card_image_of_injective _ neg_injective, two_mul]
  refine (card_le_card ?_).trans hcard
  intro i hi
  have hn := (mem_filter.mp hi).2
  simp only [hrev] at hn
  by_cases h : f i = 0
  · refine mem_union_right _ (mem_image.mpr ⟨-i, mem_filter.mpr ⟨mem_univ _, ?_⟩, neg_neg i⟩)
    intro h'
    simp [h, h'] at hn
  exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩)

/-- A narrow second slice forces columnwise antisymmetry in characteristic zero. -/
theorem odd [CharZero K] (w u : K) (hw : IsPrimitiveRoot w 5) (hu : IsPrimitiveRoot u 13)
    (F : ZMod 5 → ZMod 13 → K) (hsym : ∀ r j, F (-r) (-j) = F r j)
    (hcol : ∀ j, weight (fun r => F r j) ≤ 2)
    (ε : ZMod 13) (he : ε = 1 ∨ ε = -1)
    (h1 : ∀ j, F 1 j ≠ 0 ↔ j ^ 6 = ε) (h2 : ∀ j, F 2 j ≠ 0 ↔ j ^ 6 = -ε)
    (a c : ℕ) (ha : a ≤ 5) (hc : c ≤ 4) (hac : 2 ≤ a → c ≤ 3)
    (h0 : weight (freq w u F 0) = a) (h2' : weight (freq w u F 2) = c) :
    ∀ r j, F (-r) j = -F r j := by
  obtain ⟨v, hv, heven⟩ := even_identity w hw F hsym hcol ε he h1 h2
  have hsum (j : ZMod 13) : ∑ r, F r j = 0 := by
    have hz := even_zero u hu v hv (mode w F 0)
      (fun j => 2 * (mode w F 2 j + mode w F 2 (-j))) heven a c ha hc hac h0
      ((reflect_support u hu (mode w F 2)).trans (Nat.mul_le_mul_left 2 h2'.le))
    simpa [mode] using hz j
  obtain ⟨hz, hp⟩ := columns F hsym hcol ε he h1 h2
  intro r j
  by_cases hj : j = 0
  · subst j
    have hf : ∀ s, F s 0 = 0 := by
      have h := hsum 0
      rw [sum_eq_single_of_mem 0 (mem_univ _) (fun i _ hi =>
        by_contra fun hn => hi (hz i hn))] at h
      intro i
      by_contra hn
      exact hn (by rw [hz i hn, h])
    simp [hf]
  obtain ⟨s, hs, hs'⟩ := hp j hj
  have hn : s ≠ -s := by rcases hs' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hpair : F s j + F (-s) j = 0 := by
    rw [← sum_pair hn (f := fun i => F i j), ← hsum]
    exact sum_subset (subset_univ _) fun i _ hi => by_contra fun h =>
      hi (by simpa using hs i h)
  by_cases h : r = s ∨ r = -s
  · rcases h with rfl | rfl
    · exact add_eq_zero_iff_eq_neg.mp (add_comm _ _ |>.trans hpair)
    · rw [neg_neg]
      exact add_eq_zero_iff_eq_neg.mp hpair
  have hzero : F r j = 0 := by_contra fun he => h (hs r he)
  have hneg : F (-r) j = 0 := by
    by_contra he
    apply h
    rcases hs (-r) he with hh | hh
    · exact .inr (neg_eq_iff_eq_neg.mp hh)
    · exact .inl (neg_injective hh)
  rw [hzero, hneg, neg_zero]

end A36.Cycle65
