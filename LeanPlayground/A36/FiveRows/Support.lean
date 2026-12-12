module

public import LeanPlayground.A36.FiveRows.Constant
public import LeanPlayground.A36.FiveRows.Rows
public import LeanPlayground.A36.FiveRows.Sort
public import LeanPlayground.A36.FiveRows.Zero

/-! # Incidence inequalities for five rows at an odd prime -/

@[expose] public section

namespace A36.FiveRows

open Finset
open scoped Classical

structure Bounds {p : ℕ} [NeZero p] (S : ZMod p → Finset (ZMod 5)) (a b c : ℕ) : Prop where
  hS : ∃ j, (S j).Nonempty
  hsym : ∀ r j, -r ∈ S (-j) ↔ r ∈ S j
  hrow : ∀ r, #{j | r ∈ S j} ≤ p / 2
  hcol : ∀ j, #(S j) ≤ 2
  h1 : ∀ r, (∃ j, r ∈ S j) → p + 1 ≤ #{j | r ∈ S j} + max a b
  h2 : ∀ I : Finset (ZMod 5), #I = 2 → (∃ j, #(S j ∩ I) = 1) →
       p + 1 ≤ #{j | ∃ r ∈ I, r ∈ S j} + b
  h3 : ∀ I : Finset (ZMod 5), #I = 3 →
       (∃ j, #(S j ∩ I) = 1) → p + 1 ≤ #{j | ∃ r ∈ I, r ∈ S j} + max a c
  h3s : c < a → ∀ I : Finset (ZMod 5), #I = 3 →
       p + 1 ≤ #{j | ∃ r ∈ I, r ∈ S j} + a
  hzero : a = 0 → S 0 = ∅
  hnos : a = 0 → ∀ j, #(S j) ≠ 1
  hsum0 : a = 0 → ∀ t : ZMod 5,
       let m := #{j | ∃ r s, r ∈ S j ∧ s ∈ S j ∧ r ≠ s ∧ r + s ≠ t}
       m = 0 ∨ p + 1 ≤ m + c
  ha1 : a = 1 → ∀ j, (S j).Nonempty
  hc1 : c = 1 → ∀ j, S j = {0} ∨ (0 ∉ S j ∧ #(S j) = 2)
  hc0 : c = 1 → max a b < p → ∀ j, 0 ∉ S j

/-- A singleton in a column prevents cancellation. With a strictly largest
remaining mode, even that singleton is unnecessary. -/
theorem bounds {K : Type} [Field K] {p : ℕ} [NeZero p] [Fact p.Prime] [CharP K p]
    (hprime : 2 < p) (u : K) (hu : IsPrimitiveRoot u 5) (B : ZMod 5 → ZMod p → K)
    (hpos : ∃ r j, B r j ≠ 0) (hsym : ∀ r j, B (-r) (-j) = B r j)
    (hr : ∀ r, weight (B r) ≤ p / 2) (hc : ∀ j, weight (fun r => B r j) ≤ 2)
    (a b c : ℕ) (hbc : c ≤ b)
    (hA : ∀ l : ZMod 5, (if l = 0 then a else if l = 1 ∨ l = 4 then b else c) =
      width (fun j => ∑ r : ZMod 5, B r j * u ^ (l.val * r.val))) :
    1 ≤ c ∧ Bounds (fun j => {r | B r j ≠ 0}) a b c := by
  let A (l : ZMod 5) := if l = 0 then a else if l = 1 ∨ l = 4 then b else c
  let S (j : ZMod p) := ({r | B r j ≠ 0} : Finset (ZMod 5))
  have h0 : A 0 = a := rfl
  have h2 : A 2 = c := rfl
  have hmem (r j) : r ∈ S j ↔ B r j ≠ 0 := by simp [S]
  have hl (l : ZMod 5) : A l ≤ max a b := by
    unfold A
    split_ifs <;> omega
  have hp := positive u hu B A hA hc hsym 2 (by decide) hpos
  rw [h2] at hp
  have hh (I : Finset (ZMod 5)) (hi : ∃ j, #(S j ∩ I) = 1) :
      ∃ j, ∃ r ∈ I, B r j ≠ 0 ∧ ∀ s ∈ I, B s j ≠ 0 → s = r := by
    obtain ⟨j, hj⟩ := hi
    obtain ⟨r, he⟩ := card_eq_one.mp hj
    have hr (s) : B s j ≠ 0 ∧ s ∈ I ↔ s = r := by
      simpa only [mem_inter, hmem, mem_singleton] using
        (show s ∈ S j ∩ I ↔ s ∈ ({r} : Finset (ZMod 5)) by rw [he])
    obtain ⟨hrj, hrI⟩ := (hr r).mpr rfl
    exact ⟨j, r, hrI, hrj, fun s hs hs' => (hr s).mp ⟨hs', hs⟩⟩
  have hz (h : a = 0) := zero hprime u hu B A hA hc hsym (h0.trans h)
  have ho (h : c = 1) := constant u hu B A hA hc hsym hr 2 (by decide) (h2.trans h)
  change 1 ≤ c ∧ Bounds S a b c
  refine ⟨hp, ?_, ?_, ?_, hc,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, j, hj⟩ := hpos
    exact ⟨j, r, (hmem r j).mpr hj⟩
  · intro r j
    rw [hmem, hmem, hsym]
  · intro r
    simpa only [hmem, weight] using hr r
  · rintro r ⟨j, hj⟩
    have h := rows u hu B A hA {r} ∅ (by simp)
      ⟨j, r, mem_singleton_self _, (hmem r j).mp hj, fun _ hs _ => mem_singleton.mp hs⟩
      (max a b) (fun l _ => hl l)
    simpa [S] using h
  · intro I hI hi
    simp only [hmem]
    refine rows u hu B A hA I {0} (by rw [hI, card_singleton]) (hh I hi) b ?_
    intro l hl
    have hn : l ≠ 0 := by simpa using hl
    unfold A
    rw [ite_eq_right hn]
    split <;> omega
  · intro I hI hi
    simp only [hmem]
    refine rows u hu B A hA I {1, 4} (by rw [hI]; decide) (hh I hi) (max a c) ?_
    intro l hl
    simp only [mem_insert, mem_singleton] at hl
    unfold A
    rw [ite_eq_right hl]
    split <;> omega
  · intro ha I hI
    have huq : ∃ t ∉ ({1, 4} : Finset (ZMod 5)),
        0 < A t ∧ ∀ l ∉ ({1, 4} : Finset (ZMod 5)), l ≠ t → A l < A t := by
      refine ⟨0, by decide, by omega, fun l hn hl => ?_⟩
      simp only [mem_insert, mem_singleton] at hn
      rw [h0, show A l = c by simp only [A, ite_eq_right hl, ite_eq_right hn]]
      omega
    have hb (l) (hn : l ∉ ({1, 4} : Finset (ZMod 5))) : A l ≤ a := by
      simp only [mem_insert, mem_singleton] at hn
      unfold A
      rw [ite_eq_right hn]
      split <;> omega
    have h := rows_strong u hu B A hA I {1, 4} (by rw [hI]; decide) huq a hb
    simp only [hmem]
    omega
  · intro ha
    ext r
    simp [S, (hz ha).1]
  · exact fun ha => (hz ha).2.1
  · intro ha t
    simpa only [h2, hmem] using (hz ha).2.2 2 (by decide) t
  · intro ha j
    obtain ⟨x, hx, he⟩ := (width_one_iff _).mp ((hA 0).symm.trans (h0.trans ha))
    have h : (∑ r : ZMod 5, B r j * u ^ ((0 : ZMod 5).val * r.val)) ≠ 0 := by
      rw [he j]
      exact hx
    obtain ⟨r, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨r, (hmem r j).mpr (left_ne_zero_of_mul hne)⟩
  · intro h j
    by_cases hne : B 0 j ≠ 0
    · left
      have hcard : #(S j) = 1 := (ho h).1 j hne
      obtain ⟨r, he⟩ := card_eq_one.mp hcard
      have hm := (hmem 0 j).mpr hne
      rw [he, mem_singleton] at hm
      rw [hm, he]
    · exact Or.inr ⟨mt (hmem 0 j).mp hne, (ho h).2.1 j (not_ne_iff.mp hne)⟩
  · intro h hm j
    rw [hmem]
    exact not_ne_iff.mpr ((ho h).2.2 (fun i => (hl i).trans_lt hm) j)

end A36.FiveRows
