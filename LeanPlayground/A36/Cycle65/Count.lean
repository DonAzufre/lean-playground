module

public import LeanPlayground.A36.Cycle55.Histogram

/-!
# Counting the five-row supports on thirteen columns

The incidence bounds are linear inequalities in the same ten column
multiplicities used for eleven columns. At most six entries in a row are
nonzero, so at least one mode has width eight or more. Pairs of rows
control the case `b < 8`. For larger `b`, one uses the sums of the two
occupied row labels when `a = 0` and triples of rows otherwise.
-/

@[expose] public section

namespace A36.Cycle65

open Finset Cycle55

/-- The four remaining configurations expressed in terms of multiplicities. -/
def Profile (H : Histogram) (a b c : ℕ) : Prop :=
  let e := H.count (fun s => s = ∅)
  let l (r : ZMod 5) := H.count (fun s => r ∈ s)
  let pair (r : ZMod 5) := H.count (fun s => ¬ (r ∈ s ↔ -r ∈ s)) = 0
  (a = 0 ∧ l 1 = 6 ∧ l 2 = 6 ∧ e = 1 ∧
    H.count (fun s => ¬ (s = ∅ ∨ s = {1, -1} ∨ s = {2, -2})) = 0) ∨
  (b = 8 ∧ l 1 = 6 ∧ l 2 = 6 ∧ l 0 = 0 ∧ (min a c ≤ 2 ∨ (a = 3 ∧ c = 3 ∧ e = 1))) ∨
  (max a b = 9 ∧ l 1 = 5 ∧ l 2 = 5 ∧ c ≤ 3 ∧ a ≠ b) ∨
  (a = 11 ∧ b = 5 ∧ c = 2 ∧
    ((l 1 ≤ 4 ∧ 2 ≤ l 1 ∧ pair 1) ∨ (l 2 ≤ 4 ∧ 2 ≤ l 2 ∧ pair 2)) ∧
    l 0 + l 1 + l 2 > 13)

private theorem last_width {a b c : ℕ} (hsum : a + 2 * b + 2 * c ≤ 26)
    (hodd : a = 0 ∨ a % 2 = 1) (hpos : 1 ≤ c) (hc : ¬ (c = 1 ∧ max a b < 13))
    (hb : 8 ≤ b) (hb' : b ≠ 8) (ha : a ≠ 0) (ha' : a ≠ 1) :
    a = 3 ∧ b = 9 ∧ c = 2 := by
  omega


set_option maxHeartbeats 1300000 in
/-- Reflection reduces every pair and triple count to one of six tests. -/
theorem count_cases (H : Histogram) (a b c : ℕ)
    (hodd : a = 0 ∨ Odd a) (hsum : a + 2 * b + 2 * c ≤ 26)
    (hbc : c ≤ b) (hpos : 1 ≤ c) (hmax : max a b ≤ 13)
    (htotal : H.count (fun _ => True) = 13)
    (hS : 0 < H.count (fun s => s.Nonempty))
    (hrow : ∀ r, H.count (fun s => r ∈ s) ≤ 6)
    (h1 : ∀ r, H.count (fun s => r ∈ s) = 0 ∨ 14 ≤ H.count (fun s => r ∈ s) + max a b)
    (h2 : ∀ I : Finset (ZMod 5), #I = 2 →
       H.count (fun s => #(s ∩ I) = 1) = 0 ∨ 14 ≤ H.count (fun s => ∃ r ∈ I, r ∈ s) + b)
    (h3 : 8 ≤ b → ∀ I : Finset (ZMod 5), #I = 3 →
       H.count (fun s => #(s ∩ I) = 1) = 0 ∨ 14 ≤ H.count (fun s => ∃ r ∈ I, r ∈ s) + max a c)
    (h3s : a = 3 → b = 9 → c = 2 → ∀ I : Finset (ZMod 5), #I = 3 →
       11 ≤ H.count (fun s => ∃ r ∈ I, r ∈ s))
    (hzero : a = 0 → 0 < H.count (fun s => s = ∅) ∧ Even H.i ∧ Even H.j)
    (hnos : a = 0 → H.count (fun s => #s = 1) = 0)
    (hsum0 : a = 0 → ∀ t : ZMod 5,
       let m := H.count (fun u => ∃ r s, r ∈ u ∧ s ∈ u ∧ r ≠ s ∧ r + s ≠ t)
       m = 0 ∨ 14 ≤ m + c)
    (ha1 : a = 1 → H.count (fun s => s = ∅) = 0)
    (hc1 : c = 1 → H.count (fun s => ¬ (s = {0} ∨ (0 ∉ s ∧ #s = 2))) = 0)
    (hc0 : c = 1 → max a b < 13 → H.count (fun s => 0 ∈ s) = 0) :
    Profile H a b c := by
  have h0 := hrow 0
  have h00 := h1 0
  have h1' := hrow 1
  have h11 := h1 1
  have h2' := hrow 2
  have h22 := h1 2
  simp (config := { decide := true }) only
    [Histogram.count, Nat.zero_add, Nat.add_zero, ite_true, ite_false]
    at h0 h1' h2' h00 h11 h22 htotal hS hzero hnos ha1 hc1 hc0
  have hlarge : 8 ≤ max a b := by lia
  rw [Nat.odd_iff] at hodd
  simp (config := { decide := true }) only
    [Profile, Histogram.count, Nat.zero_add, Nat.add_zero, ite_true, ite_false]
  -- A constant outer mode would force too many double columns.
  by_cases hc : c = 1 ∧ max a b < 13
  · have := hc1 hc.1
    have := hc0 hc.1 hc.2
    exfalso
    lia (splits := 20)
  -- In the regime dominated by the zero mode, use all six pair types.
  by_cases hb : b < 8
  · have p01 := h2 {0, 1} (by decide)
    have p02 := h2 {0, 2} (by decide)
    have p12 := h2 {1, 2} (by decide)
    have p13 := h2 {1, 3} (by decide)
    have p14 := h2 {1, 4} (by decide)
    have p23 := h2 {2, 3} (by decide)
    simp (config := { decide := true }) only
      [Histogram.count, Nat.zero_add, Nat.add_zero, ite_true, ite_false]
      at p01 p02 p12 p13 p14 p23
    by_cases h : c = 1
    · have := hc1 h
      exfalso
      lia (splits := 24)
    by_cases h : a = 11
    · right; right; right
      lia (splits := 24)
    right; right; left
    lia (splits := 24)
  have hb8 : 8 ≤ b := by lia
  -- Opposite pairs occur evenly when the middle column vanishes.
  by_cases ha : a = 0
  · obtain ⟨he, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hzero ha
    have hns := hnos ha
    have s0 := hsum0 ha 0
    have s1 := hsum0 ha 1
    have s2 := hsum0 ha 2
    simp (config := { decide := true }) only
      [Histogram.count, Nat.zero_add, Nat.add_zero, ite_true, ite_false] at s0 s1 s2
    subst a
    by_cases h : b = 8
    · right; left
      lia (splits := 24)
    left
    lia (splits := 24)
  have p012 := h3 hb8 {0, 1, 2} (by decide)
  have p013 := h3 hb8 {0, 1, 3} (by decide)
  have p014 := h3 hb8 {0, 1, 4} (by decide)
  have p023 := h3 hb8 {0, 2, 3} (by decide)
  have p124 := h3 hb8 {1, 2, 4} (by decide)
  have p123 := h3 hb8 {1, 2, 3} (by decide)
  simp (config := { decide := true }) only
    [Histogram.count, Nat.zero_add, Nat.add_zero, ite_true, ite_false]
    at p012 p013 p014 p023 p124 p123
  by_cases hb' : b = 8
  · right; left
    lia (splits := 24)
  right; right; left
  by_cases ha' : a = 1
  · have he := ha1 ha'
    lia (splits := 24)
  -- When (a, b, c) = (3, 9, 2), no triple needs a singleton witness.
  obtain ⟨ha3, hb9, hc2⟩ := last_width hsum hodd hpos hc hb8 hb' ha ha'
  have h := h3s ha3 hb9 hc2
  clear p012 p013 p014 p023 p124 p123
  have q012 := h {0, 1, 2} (by decide)
  have q013 := h {0, 1, 3} (by decide)
  have q014 := h {0, 1, 4} (by decide)
  have q023 := h {0, 2, 3} (by decide)
  have q124 := h {1, 2, 4} (by decide)
  have q123 := h {1, 2, 3} (by decide)
  simp (config := { decide := true }) only
    [Histogram.count, Nat.zero_add, Nat.add_zero, ite_true, ite_false]
    at q012 q013 q014 q023 q124 q123
  lia (splits := 24)

end A36.Cycle65
