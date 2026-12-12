module

public import LeanPlayground.A36.Cycle55.Histogram

/-!
# The support inequalities on the 55-cycle

The three widths are `a` for the zero mode and `b ≥ c` for the two pairs
of opposite modes. Every occupied row needs a mode of width at least seven.
If the maximum is attained by the zero mode, bounds on pairs of rows suffice
after handling the constant mode separately. Otherwise the budget leaves
`a = 0, 1, 3`. These use pair sums or bounds on triples of rows.

Each count expands into a linear expression in the ten multiplicities of
column types. Reflection allows one representative of each pair of opposite
subsets. The remaining contradictions use linear integer arithmetic.
-/

@[expose] public section

namespace A36.Cycle55

open Finset

set_option maxHeartbeats 700000 in
/-- No nonempty column histogram meets the bounds from all the modes. -/
theorem count_impossible (H : Histogram) (a b c : ℕ)
    (hodd : a = 0 ∨ Odd a) (hsum : a + 2 * b + 2 * c ≤ 22)
    (hbc : c ≤ b) (hpos : 1 ≤ c) (hmax : max a b ≤ 11)
    (htotal : H.count (fun _ => True) = 11)
    (hS : 0 < H.count (fun s => s.Nonempty))
    (hrow : ∀ r, H.count (fun s => r ∈ s) ≤ 5)
    (h1 : ∀ r, H.count (fun s => r ∈ s) = 0 ∨ 12 ≤ H.count (fun s => r ∈ s) + max a b)
    (h2 : ∀ I : Finset (ZMod 5), #I = 2 →
       H.count (fun s => #(s ∩ I) = 1) = 0 ∨ 12 ≤ H.count (fun s => ∃ r ∈ I, r ∈ s) + b)
    (h3 : a = 1 → 7 ≤ b → ∀ I : Finset (ZMod 5), #I = 3 →
       H.count (fun s => #(s ∩ I) = 1) = 0 ∨ 12 ≤ H.count (fun s => ∃ r ∈ I, r ∈ s) + c)
    (h3s : a = 3 → b = 7 → c = 2 → ∀ I : Finset (ZMod 5), #I = 3 →
       9 ≤ H.count (fun s => ∃ r ∈ I, r ∈ s))
    (hzero : a = 0 → 0 < H.count (fun s => s = ∅) ∧ Even H.i ∧ Even H.j)
    (hnos : a = 0 → H.count (fun s => #s = 1) = 0)
    (hsum0 : a = 0 → ∀ t : ZMod 5,
       let m := H.count (fun u => ∃ r s, r ∈ u ∧ s ∈ u ∧ r ≠ s ∧ r + s ≠ t)
       m = 0 ∨ 12 ≤ m + c)
    (ha1 : a = 1 → H.count (fun s => s = ∅) = 0)
    (hc1 : c = 1 → H.count (fun s => ¬ (s = {0} ∨ (0 ∉ s ∧ #s = 2))) = 0)
    (hc0 : c = 1 → max a b < 11 → H.count (fun s => 0 ∈ s) = 0) :
    False := by
  have h0 := hrow 0
  have h00 := h1 0
  have h1' := hrow 1
  have h11 := h1 1
  have h2' := hrow 2
  have h22 := h1 2
  simp (config := { decide := true }) only
    [Histogram.count, Nat.zero_add, Nat.add_zero, ite_true, ite_false]
    at h0 h1' h2' h00 h11 h22 htotal hS hzero hnos ha1 hc1 hc0
  -- Every occupied row has at most five of the eleven entries.
  have hlarge : 7 ≤ max a b := by lia
  rw [Nat.odd_iff] at hodd
  have hw : (c = 1 ∧ max a b < 11) ∨ b ≤ 4 ∨ (a = 7 ∧ b = 5) ∨
      (7 ≤ b ∧ (a = 0 ∧ c ≤ 4 ∨ a = 1 ∧ c ≤ 3 ∨ a = 3 ∧ b = 7 ∧ c = 2)) := by
    lia (splits := 20)
  rcases hw with ⟨hc, hlt⟩ | hb | ⟨rfl, rfl⟩ | ⟨hb7, hbig⟩
  · -- The four remaining rows cannot accommodate eleven double columns.
    have h := hc1 hc
    have h' := hc0 hc hlt
    lia
  · -- Different row supports have a union of size at least eight.
    have p01 := h2 {0, 1} (by decide)
    have p02 := h2 {0, 2} (by decide)
    have p12 := h2 {1, 2} (by decide)
    have p13 := h2 {1, 3} (by decide)
    have p14 := h2 {1, 4} (by decide)
    have p23 := h2 {2, 3} (by decide)
    simp (config := { decide := true }) only
      [Histogram.count, Nat.zero_add, Nat.add_zero, ite_true, ite_false]
      at p01 p02 p12 p13 p14 p23
    lia (splits := 20)
  · -- Here every nonempty row has size five.
    have p01 := h2 {0, 1} (by decide)
    have p02 := h2 {0, 2} (by decide)
    have p12 := h2 {1, 2} (by decide)
    simp (config := { decide := true }) only
      [Histogram.count, Nat.zero_add, Nat.add_zero, ite_true, ite_false]
      at p01 p02 p12
    lia (splits := 20)
  rcases hbig with ⟨haz, hc⟩ | ⟨ha, hc⟩ | ⟨h3', hb, hc⟩
  · -- With no zero mode, the two opposite pairs have even multiplicity.
    have hw : b + c ≤ 11 := by lia
    obtain ⟨he, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hzero haz
    have hns := hnos haz
    have s0 := hsum0 haz 0
    have s1 := hsum0 haz 1
    have s2 := hsum0 haz 2
    simp (config := { decide := true }) only
      [Histogram.count, Nat.zero_add, Nat.add_zero, ite_true, ite_false] at s0 s1 s2
    subst a
    lia (splits := 20)
  · -- A constant nonzero mode excludes empty columns.
    have hw : b + c ≤ 10 := by lia
    have he := ha1 ha
    have p012 := h3 ha hb7 {0, 1, 2} (by decide)
    have p013 := h3 ha hb7 {0, 1, 3} (by decide)
    have p014 := h3 ha hb7 {0, 1, 4} (by decide)
    have p023 := h3 ha hb7 {0, 2, 3} (by decide)
    have p124 := h3 ha hb7 {1, 2, 4} (by decide)
    have p123 := h3 ha hb7 {1, 2, 3} (by decide)
    simp (config := { decide := true }) only
      [Histogram.count, Nat.zero_add, Nat.add_zero, ite_true, ite_false]
      at p012 p013 p014 p023 p124 p123
    subst a
    lia (splits := 20)
  -- At widths (3, 7, 2), every triple covers at least nine columns.
  have h := h3s h3' hb hc
  have p012 := h {0, 1, 2} (by decide)
  have p013 := h {0, 1, 3} (by decide)
  have p014 := h {0, 1, 4} (by decide)
  have p023 := h {0, 2, 3} (by decide)
  have p124 := h {1, 2, 4} (by decide)
  have p123 := h {1, 2, 3} (by decide)
  simp (config := { decide := true }) only
    [Histogram.count, Nat.zero_add, Nat.add_zero, ite_true, ite_false]
    at p012 p013 p014 p023 p124 p123
  subst a b c
  lia (splits := 20)

end A36.Cycle55
