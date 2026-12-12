module

public import LeanPlayground.A36.Cycle65.MinorCheck
import Mathlib.Tactic.Ring

/-!
# The two extreme levels cannot both have quadratic supports

Each narrow odd slice has one or two opposite pairs of nonzero entries.
One pair gives only eight nonzero entries on the wide slice. Two pairs
force a null vector of a two by two minor, and the other level rules
out a column with a single nonzero entry. The determinant then survives
reduction in characteristic thirteen.
-/

@[expose] public section

namespace A36.Cycle65

open Finset IsLocalRing Folded
open scoped Classical

variable {K : Type*} [Field K] {V : ValuationSubring K}

private def entry (d : V) (i j : ZMod 13) : V :=
  (if i = j then d else 0) + (qrSign (i-j) : V)

private def M (d : V) (i j : ZMod 13) : V :=
  entry d i j - entry d i (-j)

private theorem reduce_entry {d : V} (hd : residue V d = 0) (i j : ZMod 13) :
    residue V (M d i j) = (L i j : ResidueField V) := by
  simp [M, entry, L, apply_ite (residue V), hd]

private theorem cast_zero [CharP (ResidueField V) 13] (a : ℤ) :
    (a : ResidueField V) = 0 ↔ (a : ZMod 13) = 0 := by
  rw [CharP.intCast_eq_zero_iff _ 13, CharP.intCast_eq_zero_iff (ZMod 13) 13]

private theorem M_zero [CharP (ResidueField V) 13] {d : V} (hd : residue V d = 0)
    (i j : ZMod 13) (hj : j ≠ 0) : (M d i j : K) = 0 ↔ L i j = 0 := by
  change V.subtype (M d i j) = (0 : K) ↔ L i j = 0
  rw [map_eq_zero_iff V.subtype V.subtype_injective]
  constructor
  · intro h
    have he := reduce_entry hd i j
    rw [h, map_zero, eq_comm, cast_zero] at he
    exact (diag i j hj he).1
  · intro h
    obtain ⟨_, h1, h2⟩ := diag i j hj (by rw [h, Int.cast_zero])
    rw [M, entry, entry, ite_eq_right h1, ite_eq_right h2, zero_add, zero_add]
    simpa only [L, Int.cast_sub, Int.cast_zero] using congrArg (Int.cast : ℤ → V) h

private theorem matrix_form (d : V) (y : ZMod 13 → K) (i : ZMod 13) :
    (d : K) * y i + ∑ j, (qrSign (i-j) : K) * y j =
      ∑ j, (entry d i j : K) * y j := by
  simp [entry, add_mul, sum_add_distrib, apply_ite (fun a : V => (a : K)), ite_mul]

private theorem group_pair {y : ZMod 13 → K} (hy : ∀ j, y (-j) = -y j)
    (d : V) (i j : ZMod 13) :
    (entry d i j : K) * y j + (entry d i (-j) : K) * y (-j) =
      (M d i j : K) * y j := by
  rw [hy, mul_neg, ← sub_eq_add_neg]
  simp [M, sub_mul]

private theorem sum_on {y : ZMod 13 → K} (S : Finset (ZMod 13))
    (hS : ∀ j, y j ≠ 0 → j ∈ S) (d : V) (i : ZMod 13) :
    (d : K) * y i + ∑ j, (qrSign (i-j) : K) * y j =
      ∑ j ∈ S, (entry d i j : K) * y j := by
  rw [matrix_form]
  symm
  refine sum_subset (subset_univ S) fun j _ hj => ?_
  rw [not_ne_iff.mp (mt (hS j) hj), mul_zero]

private theorem opposite : ∀ j : ZMod 13, j ≠ 0 → j ≠ -j := by decide +kernel

private theorem separate : ∀ s t : ZMod 13, good s t →
    s ∉ ({-s, t, -t} : Finset (ZMod 13)) ∧ -s ∉ ({t, -t} : Finset (ZMod 13)) ∧ t ≠ -t := by
  decide +kernel

private theorem pair_support {y : ZMod 13 → K}
    (hy : ∀ j, y (-j) = -y j) (hle : weight y ≤ 4)
    {s t : ZMod 13} (hg : good s t) (hs : y s ≠ 0) (ht : y t ≠ 0) :
    ∀ j, y j ≠ 0 → j ∈ ({s, -s, t, -t} : Finset (ZMod 13)) := by
  obtain ⟨h1, h2, h3⟩ := separate s t hg
  have he : ({s, -s, t, -t} : Finset (ZMod 13)) = ({j | y j ≠ 0} : Finset (ZMod 13)) := by
    refine eq_of_subset_of_card_le ?_ ?_
    · simp [insert_subset_iff, hy, hs, ht]
    · rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_pair h3]
      exact hle
  rw [he]
  exact fun j hj => mem_filter.mpr ⟨mem_univ _, hj⟩

private theorem pair_sum {y : ZMod 13 → K} (hy : ∀ j, y (-j) = -y j)
    (d : V) (i : ZMod 13) {s t : ZMod 13} (hg : good s t)
    (hS : ∀ j, y j ≠ 0 → j ∈ ({s, -s, t, -t} : Finset (ZMod 13))) :
    (d : K) * y i + ∑ j, (qrSign (i-j) : K) * y j =
      (M d i s : K) * y s + (M d i t : K) * y t := by
  obtain ⟨h1, h2, h3⟩ := separate s t hg
  rw [sum_on _ hS, sum_insert h1, sum_insert h2, sum_pair h3, ← add_assoc,
    group_pair hy, group_pair hy]

private theorem one_pair {x y : ZMod 13 → K} (h : Relation x y)
    {s : ZMod 13} (hs : y s ≠ 0) (hs0 : s ≠ 0)
    (hS : ∀ j, y j ≠ 0 → j ∈ ({s, -s} : Finset (ZMod 13))) :
    weight x + weight y < 12 := by
  obtain ⟨_, hy, V, d, hc, hd, hz⟩ := h
  have hi (i) : x i = 0 ↔ L i s = 0 := by
    rw [hz, sum_on _ hS, sum_pair (opposite s hs0), group_pair hy,
      mul_eq_zero, or_iff_left hs, M_zero hd i s hs0]
  have hw : weight x = 8 := by
    unfold weight
    simp only [Ne, hi]
    exact countRow _ hs0
  have hle : weight y ≤ 2 := by
    rw [← card_pair (opposite s hs0)]
    exact card_le_card (fun j hj => hS j (mem_filter.mp hj).2)
  omega

private theorem two_pairs [CharZero K] {x y : ZMod 13 → K} (h : Relation x y)
    (hsum : weight x + weight y = 12) :
    ∃ s t, good s t ∧ y s ≠ 0 ∧ y t ≠ 0 := by
  obtain ⟨s, hs⟩ : ∃ s, y s ≠ 0 := by
    by_contra! hz
    obtain ⟨_, _, V, d, _, _, he⟩ := h
    have hx (i) : x i = 0 := (he i).mpr (by simp [hz])
    simp [weight, hx, hz] at hsum
  have hy : y 0 = 0 := by
    have he := h.2.1 0
    rw [neg_zero] at he
    have h2 : (2 : K) * y 0 = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hs0 : s ≠ 0 := fun he => hs (he ▸ hy)
  have hne : ¬ ∀ j, y j ≠ 0 → j ∈ ({s, -s} : Finset (ZMod 13)) := by
    intro hS
    exact hsum.not_lt (one_pair h hs hs0 hS)
  push Not at hne
  obtain ⟨t, ht, ht'⟩ := hne
  have ht0 : t ≠ 0 := fun he => ht (he ▸ hy)
  simp only [mem_insert, mem_singleton, not_or] at ht'
  exact ⟨s, t, ⟨hs0, ht0, Ne.symm ht'.1, fun e => ht'.2 (by rw [e, neg_neg])⟩, hs, ht⟩

private theorem same_zero [CharP (ResidueField V) 13] {d : V} (hd : residue V d = 0)
    {s t : ZMod 13} (hg : good s t) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (i : ZMod 13) (he : (M d i s : K) * a + (M d i t : K) * b = 0) :
    L i s = 0 ↔ L i t = 0 := by
  rw [← M_zero hd i s hg.1, ← M_zero hd i t hg.2.1]
  constructor
  · intro h
    rw [h, zero_mul, zero_add] at he
    exact (mul_eq_zero.mp he).resolve_right hb
  · intro h
    rw [h, zero_mul, add_zero] at he
    exact (mul_eq_zero.mp he).resolve_right ha

private theorem det_zero [CharP (ResidueField V) 13] {d : V} (hd : residue V d = 0)
    {a b : K} (ha : a ≠ 0) (i j s t : ZMod 13)
    (hi : (M d i s : K) * a + (M d i t : K) * b = 0)
    (hj : (M d j s : K) * a + (M d j t : K) * b = 0) :
    ((L i s * L j t - L i t * L j s : ℤ) : ZMod 13) = 0 := by
  have he : M d i s * M d j t - M d i t * M d j s = 0 := by
    apply V.subtype_injective
    rw [map_sub, map_mul, map_mul, map_zero]
    apply mul_right_cancel₀ ha
    calc
      _ = (M d j t : K) * ((M d i s : K) * a + (M d i t : K) * b) -
          (M d i t : K) * ((M d j s : K) * a + (M d j t : K) * b) := by
            simp only [ValuationSubring.subtype_apply]
            ring
      _ = _ := by rw [hi, hj]; ring
  rw [← cast_zero (V := V)]
  simpa only [map_sub, map_mul, reduce_entry hd, map_zero,
    Int.cast_sub, Int.cast_mul] using congrArg (residue V) he

/-- A narrow slice at either extreme cannot be disjoint from the wide
slice of the opposite extreme in both directions. -/
theorem paired [CharZero K] (x y u v : ZMod 13 → K)
    (h : Relation x y) (g : Relation u v) (hy : weight y ≤ 4) (hv : weight v ≤ 4)
    (hs : weight x + weight y = 12) (ht : weight u + weight v = 12)
    (hd : ∀ i, x i ≠ 0 → v i = 0) (he : ∀ i, u i ≠ 0 → y i = 0) : False := by
  obtain ⟨s, t, hst, hys, hyt⟩ := two_pairs h hs
  obtain ⟨i, j, hij, hvi, hvj⟩ := two_pairs g ht
  obtain ⟨_, hy', V, d, hc, hd', hx⟩ := h
  obtain ⟨_, hv', W, f, hf, hf', hu⟩ := g
  have hh (k) (hk : v k ≠ 0) :
      (M d k s : K) * y s + (M d k t : K) * y t = 0 := by
    rw [← pair_sum hy' d k hst (pair_support hy' hy hst hys hyt)]
    exact (hx k).mp (not_ne_iff.mp (mt (hd k) hk))
  have hh' : (M f s i : K) * v i + (M f s j : K) * v j = 0 := by
    rw [← pair_sum hv' f s hij (pair_support hv' hv hij hvi hvj)]
    exact (hu s).mp (not_ne_iff.mp (mt (he s) hys))
  exact minors i j s t hij hst
    (same_zero hd' hst hys hyt i (hh i hvi))
    (same_zero hd' hst hys hyt j (hh j hvj))
    (same_zero hf' hij hvi hvj s hh')
    (det_zero hd' hys i j s t (hh i hvi) (hh j hvj))

end A36.Cycle65
