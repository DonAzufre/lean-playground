module

public import LeanPlayground.A36.Cycle35.Dominant
public import LeanPlayground.A36.Cycle35.Five
public import LeanPlayground.A36.Cycle35.Six
public import LeanPlayground.A36.Cycle35.Frequency
public import Mathlib.Algebra.Field.Basic

/-!
# Excluding every support pattern on the 35-cycle

The four nonzero frequencies occur in pairs. The larger pair has weight
at most six per slice. Its size determines which incidence bound to use.
-/

@[expose] public section

namespace A36.Cycle35

open Finset
open scoped Classical

private theorem weaken {B : R → Finset S} {k m n : ℕ}
    (h : Bound B k m) (hle : n ≤ m) : Bound B k n :=
  fun I hI hh => hle.trans (h I hI hh)

private theorem impossible (F B : R → Finset S) (A : R → ℕ)
    (hp : ∃ r, (B r).Nonempty) (hs : ∀ r, B r ⊆ F r)
    (hr : ∀ r, #(F r) ≤ 3) (hc : ∀ j, #(col F j) ≤ 2)
    (hsym : ∀ l, A (-l) = A l) (htotal : ∑ l, A l = ∑ r, #(F r))
    (hb : ∀ (I J : Finset R), #I = #J + 1 → Hits B I →
      ∀ m : ℕ, (∀ l ∉ J, A l ≤ m) → 8 ≤ #(I.biUnion B) + m) : False := by
  have hr' (r) : #(B r) ≤ 3 := (card_le_card (hs r)).trans (hr r)
  have hc' (j) : #(col B j) ≤ 2 := by
    refine (card_le_card ?_).trans (hc j)
    exact fun r h => mem_col.mpr (hs r (mem_col.mp h))
  obtain ⟨a, b, c, ha, hcp, hcb, h1, h2, h3, h5⟩ := frequency B A hp hc' hsym hb
  have ht := total_le F hc
  rw [htotal] at ha
  have hmax : 5 ≤ max a b := by
    obtain ⟨r, j, hj⟩ := hp
    have h := h1 _ (card_singleton r) ⟨j, by simp [hj]⟩
    simp only [singleton_biUnion] at h
    have := hr' r
    omega
  by_cases hsmall : b ≤ 3
  · exact dominant B hp hr' hc' (weaken h2 (by omega))
  by_cases hmid : b = 5
  · exact five F B hp hs hr hc hc' (weaken h1 (by omega)) h3 (by omega) (by omega)
  exact six B hp hr' hc' (weaken h3 (by omega)) (weaken h5 (by omega))

/-- The frequency bounds from reduction are incompatible with a nonzero
subpattern of the original support. -/
theorem count {K L : Type*} [Field K] [Field L]
    (F : ZMod 5 → ZMod 7 → K) (B : ZMod 5 → ZMod 7 → L) (A : ZMod 5 → ℕ)
    (hpos : ∃ r j, B r j ≠ 0) (hsub : ∀ r j, B r j ≠ 0 → F r j ≠ 0)
    (hrow : ∀ r, weight (F r) ≤ 3) (hcol : ∀ j, weight (fun r => F r j) ≤ 2)
    (hsym : ∀ l, A (-l) = A l) (htotal : ∑ l, A l = weight (Function.uncurry F))
    (hr : ∀ (I J : Finset (ZMod 5)), #I = #J + 1 →
      (∃ j, ∃ r ∈ I, B r j ≠ 0 ∧ ∀ s ∈ I, B s j ≠ 0 → s = r) →
      ∀ m : ℕ, (∀ l ∉ J, A l ≤ m) → 8 ≤ #{j | ∃ r ∈ I, B r j ≠ 0} + m) : False := by
  let U := fun r => ({j | F r j ≠ 0} : Finset S)
  let V := fun r => ({j | B r j ≠ 0} : Finset S)
  refine impossible U V A ?_ ?_ hrow ?_ hsym ?_ ?_
  · obtain ⟨r, j, hj⟩ := hpos
    exact ⟨r, j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  · intro r j hj
    exact mem_filter.mpr ⟨mem_univ _, hsub r j (mem_filter.mp hj).2⟩
  · intro j
    simpa [weight, col, U] using hcol j
  · rw [htotal]
    simp only [weight, U, card_filter, Fintype.sum_prod_type, Function.uncurry_apply_pair]
    rfl
  · rintro I J hIJ ⟨j, hj⟩ m hm
    obtain ⟨r, he⟩ := card_eq_one.mp hj
    have he' (s) : B s j ≠ 0 ∧ s ∈ I ↔ s = r := by
      simpa [V] using (show s ∈ col V j ∩ I ↔ s ∈ ({r} : Finset R) by rw [he])
    obtain ⟨hrj, hrI⟩ := (he' r).mpr rfl
    have ht := hr I J hIJ ⟨j, r, hrI, hrj, fun s hs hs' => (he' s).mp ⟨hs', hs⟩⟩ m hm
    have hu : I.biUnion V = ({j | ∃ r ∈ I, B r j ≠ 0} : Finset S) := by
      ext k
      simp [V]
    rwa [hu]

end A36.Cycle35
