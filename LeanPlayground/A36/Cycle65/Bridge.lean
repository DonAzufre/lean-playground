module

public import LeanPlayground.A36.Cycle65.Enumeration
public import LeanPlayground.A36.FiveRows.Support

/-! # From the five Fourier widths to the four cases on thirteen columns -/

@[expose] public section

namespace A36.Cycle65

open Finset FiveRows
open scoped Classical

variable {K : Type} [Field K] [CharP K 13]

/-- The general inequalities on five rows give the hypotheses of the support count. -/
theorem bridge (u : K) (hu : IsPrimitiveRoot u 5) (B : ZMod 5 → ZMod 13 → K)
    (hpos : ∃ r j, B r j ≠ 0) (hsym : ∀ r j, B (-r) (-j) = B r j)
    (hr : ∀ r, weight (B r) ≤ 6) (hc : ∀ j, weight (fun r => B r j) ≤ 2)
    (a b c : ℕ) (hodd : a = 0 ∨ Odd a) (ht : a + 2 * b + 2 * c ≤ 26)
    (hbc : c ≤ b) (hmax : max a b ≤ 13)
    (hA : ∀ l : ZMod 5, (if l = 0 then a else if l = 1 ∨ l = 4 then b else c) =
      width (fun j => ∑ r : ZMod 5, B r j * u ^ (l.val * r.val))) :
    1 ≤ c ∧ Cases (fun j => {r | B r j ≠ 0}) a b c := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨hp, H⟩ := bounds (by decide) u hu B hpos hsym hr hc a b c hbc hA
  refine ⟨hp, support_cases _ a b c hodd ht hbc hp hmax H.hS H.hsym H.hrow H.hcol
    H.h1 H.h2 (fun _ => H.h3) ?_ H.hzero H.hnos H.hsum0 H.ha1 H.hc1 H.hc0⟩
  intro ha _ h2 I hI
  have := H.h3s (by omega) I hI
  omega

/-- The union of rows zero and one has six entries. Oddness leaves
the central column empty, so the last pair of modes cannot be constant. -/
theorem odd_widths (u : K) (hu : IsPrimitiveRoot u 5) (B : ZMod 5 → ZMod 13 → K)
    (hsym : ∀ r j, B (-r) (-j) = B r j)
    (hr : ∀ r, weight (B r) ≤ 6) (hc : ∀ j, weight (fun r => B r j) ≤ 2)
    (a b c : ℕ) (hbc : c ≤ b)
    (hA : ∀ l : ZMod 5, (if l = 0 then a else if l = 1 ∨ l = 4 then b else c) =
      width (fun j => ∑ r : ZMod 5, B r j * u ^ (l.val * r.val)))
    (h0 : ∀ j, B 0 j = 0) (h1 : ∀ j, B 1 (-j) = -B 1 j)
    (h2 : ∀ j, B 2 (-j) = -B 2 j) (hw : weight (B 1) = 6) :
    8 ≤ b ∧ 2 ≤ c := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < weight (B 1) by omega)
  have hn := (mem_filter.mp hj).2
  obtain ⟨hp, H⟩ := bounds (by decide) u hu B ⟨1, j, hn⟩ hsym hr hc a b c hbc hA
  constructor
  · have h := H.h2 {0, 1} (by decide) ⟨j, by
      rw [inter_insert_of_notMem (by simp [h0]), inter_singleton_of_mem (by simp [hn]),
        card_singleton]⟩
    have h' : 14 ≤ weight (B 1) + b := by simpa [weight, h0] using h
    omega
  · have hne : (2 : K) ≠ 0 := by
      exact_mod_cast (mt (CharP.cast_eq_zero_iff K 13 2).mp (by decide : ¬ 13 ∣ 2))
    have hz (r : ZMod 5) (h : ∀ j, B r (-j) = -B r j) : B r 0 = 0 := by
      apply (mul_eq_zero.mp (show (2 : K) * B r 0 = 0 from ?_)).resolve_left hne
      rw [two_mul, ← sub_neg_eq_add, ← h 0, neg_zero, sub_self]
    have hzero (r : ZMod 5) : B r 0 = 0 := by
      have hs (s : ZMod 5) : B (-s) 0 = B s 0 := by simpa using hsym s 0
      rcases (by decide : ∀ i : ZMod 5, i = 0 ∨ i = 1 ∨ i = -1 ∨ i = 2 ∨ i = -2) r with
        rfl | rfl | rfl | rfl | rfl
      · exact h0 _
      · exact hz _ h1
      · exact (hs _).trans (hz _ h1)
      · exact hz _ h2
      · exact (hs _).trans (hz _ h2)
    by_contra! h
    simpa [hzero] using H.hc1 (by omega) 0

end A36.Cycle65
