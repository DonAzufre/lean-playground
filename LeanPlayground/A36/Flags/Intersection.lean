module

public import LeanPlayground.A36.Flags.Prime
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension bounds for prescribed supports in prime order

A subspace of dimension `m` has a nonzero vector vanishing on any
`m-1` coordinates. On an even subspace we can choose these coordinates
from distinct two-element reflection orbits. The additive uncertainty
inequality then bounds the dimension in terms of the two supports.
-/

@[expose] public section

namespace A36.Flags

open Finset Module ThreePrime

variable {q : ℕ} [NeZero q] (hq : Nat.Prime q) (s t : Finset (ZMod q))
  (V : Submodule ℂ (ZMod q → ℂ))
  (hs : ∀ f ∈ V, ∀ j, f j ≠ 0 → j ∈ s)
  (ht : ∀ f ∈ V, ∀ j, transform f j ≠ 0 → j ∈ t)

private theorem restrict_bound (A : Finset (ZMod q))
    (h : ∀ f ∈ V, (∀ j ∈ A, f j = 0) → f = 0) : finrank ℂ V ≤ #A := by
  let L : V →ₗ[ℂ] (A → ℂ) :=
    { toFun := fun f j => f.val j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    exact Subtype.ext (h f.val f.property fun j hj => congrFun hf ⟨j, hj⟩)
  simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_injective hL

private theorem vanishing (A : Finset (ZMod q)) (hA : #A < finrank ℂ V) :
    ∃ f ∈ V, f ≠ 0 ∧ ∀ j ∈ A, f j = 0 := by
  by_contra h
  exact hA.not_ge (restrict_bound V A fun f hf hz =>
    by_contra fun hn => h ⟨f, hf, hn, hz⟩)

include hq hs ht

private theorem lost (B : Finset (ZMod q)) (hB : B ⊆ s) (f : ZMod q → ℂ)
    (hf : f ∈ V) (hn : f ≠ 0) (hz : ∀ j ∈ B, f j = 0) :
    q + #B < #s + #t := by
  have hw : weight f ≤ #(s \ B) := by
    apply card_le_card
    intro j hj
    have hj' := (mem_filter.mp hj).2
    exact mem_sdiff.mpr ⟨hs f hf j hj', fun h => hj' (hz j h)⟩
  have hw' : weight (transform f) ≤ #t := by
    apply card_le_card
    exact fun j hj => ht f hf j (mem_filter.mp hj).2
  have := prime_uncertainty hq f hn
  have := card_sdiff_add_card_eq_card hB
  omega

/-- Dimension of the intersection of a coordinate space and a Fourier
coordinate space in prime order. -/
theorem intersection : finrank ℂ V ≤ #s + #t - q := by
  by_cases hv : finrank ℂ V = 0
  · omega
  have hv' : finrank ℂ V ≤ #s := by
    apply restrict_bound V s
    intro f hf hz
    exact funext fun j => by_contra fun hj => hj (hz j (hs f hf j hj))
  obtain ⟨A, hA, he⟩ := exists_subset_card_eq (show finrank ℂ V - 1 ≤ #s by omega)
  obtain ⟨f, hf, hn, hz⟩ := vanishing V A (by omega)
  have := lost hq s t V hs ht A hA f hf hn hz
  omega

/-- The stronger dimension bound for even vectors, without requiring
either prescribed support to be invariant under reflection. -/
theorem intersection_even (he : ∀ f ∈ V, ∀ j, f (-j) = f j) (hqodd : Odd q) :
    finrank ℂ V ≤ (#s + #t + 1 - q) / 2 := by
  by_cases hv : finrank ℂ V = 0
  · omega
  let H := s.filter fun j => -j ∈ s ∧ j.val < (-j).val
  have hv' : finrank ℂ V ≤ #(insert 0 H) := by
    apply restrict_bound V (insert 0 H)
    intro f hf hz
    funext j
    change f j = 0
    by_contra hj
    have hj' : -j ∈ s := hs f hf _ (by rwa [he f hf])
    have hj'' := hs f hf j hj
    rcases lt_trichotomy j.val (-j).val with hlt | heq | hgt
    · exact hj (hz j (mem_insert_of_mem (mem_filter.mpr ⟨hj'', hj', hlt⟩)))
    · have hfix := (ZMod.neg_eq_self_iff j).mp (ZMod.val_injective q heq.symm)
      have hod := Nat.odd_iff.mp hqodd
      have hj0 : j = 0 := hfix.resolve_right (by omega)
      exact hj (hz j (mem_insert.mpr (Or.inl hj0)))
    · apply hj
      rw [← he f hf]
      exact hz (-j) (mem_insert_of_mem (mem_filter.mpr ⟨hj', by simpa using And.intro hj'' hgt⟩))
  have hh : finrank ℂ V - 1 ≤ #H := by
    have := card_insert_le 0 H
    omega
  obtain ⟨A, hA, ha⟩ := exists_subset_card_eq hh
  obtain ⟨f, hf, hn, hz⟩ := vanishing V A (by omega)
  let B := A.image Neg.neg
  have hd : Disjoint A B := by
    rw [disjoint_left]
    intro j hj hj'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj'
    have h₁ := (mem_filter.mp (hA hi)).2.2
    have h₂ := (mem_filter.mp (hA hj)).2.2
    rw [neg_neg] at h₂
    exact h₁.not_ge h₂.le
  have hs' : A ∪ B ⊆ s := by
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact (mem_filter.mp (hA hj)).1
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact (mem_filter.mp (hA hi)).2.1
  have hz' (j) (hj : j ∈ A ∪ B) : f j = 0 := by
    rcases mem_union.mp hj with hj | hj
    · exact hz j hj
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      rw [he f hf, hz i hi]
  have h := lost hq s t V hs ht _ hs' f hf hn hz'
  have hb : #B = #A := card_image_of_injective A neg_injective
  rw [card_union_of_disjoint hd, hb] at h
  omega

end A36.Flags
