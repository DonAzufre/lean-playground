module

public import LeanPlayground.E17.Basic

/-!
# Encoding supports on a three-by-three grid

A nonnegative branch weight is represented by its positive support.
Bit 3i+j records the word (i,j). Combining siblings adds their weights,
which takes a union on the bit masks.
-/
@[expose] public noncomputable section
namespace E17.Grid

abbrev G := Fin 3 × Fin 3
abbrev W := G → ℝ

def idx (x : G) : ℕ := 3 * x.1.val + x.2.val

def collectMask (p : W) : List G → ℕ
  | [] => 0
  | x :: xs => (if p x ≠ 0 then 2 ^ idx x else 0) ||| collectMask p xs

def mask (p : W) : ℕ := collectMask p (Finset.univ : Finset G).toList

theorem idx_lt (x : G) : idx x < 9 := by unfold idx; omega

theorem idx_injective : Function.Injective idx := by
  intro x y he
  unfold idx at he
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem idx_surj {i : ℕ} (hi : i < 9) : ∃ x : G, idx x = i :=
  ⟨(⟨i/3, by omega⟩, ⟨i%3, by omega⟩), Nat.div_add_mod i 3⟩

private theorem collectMask_bit (p : W) (xs : List G) (i : ℕ) :
    (collectMask p xs).testBit i = true ↔ ∃ x ∈ xs, idx x = i ∧ p x ≠ 0 := by
  induction xs with
  | nil => simp [collectMask]
  | cons x xs ih =>
    simp only [collectMask, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons]
    by_cases h : p x = 0
    · simp only [h, ne_eq, not_true_eq_false, ite_false, Nat.zero_testBit,
        Bool.false_eq_true, false_or]
      grind
    · rw [ite_eq_left h, Nat.testBit_two_pow, decide_eq_true_eq]
      grind

theorem mask_bit (p : W) (i : ℕ) :
    (mask p).testBit i = true ↔ ∃ x : G, idx x = i ∧ p x ≠ 0 := by
  simp [mask, collectMask_bit]

theorem mask_lt (p : W) : mask p < 512 := by
  by_contra! h
  obtain ⟨i, hi, hbit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (n := 9) h
  obtain ⟨x, hx, _⟩ := (mask_bit p i).mp hbit
  exact hi.not_gt (hx ▸ idx_lt x)

theorem hit {p : W} (x : G) : (mask p).testBit (idx x) = true ↔ p x ≠ 0 := by
  simp [mask_bit, idx_injective.eq_iff]

theorem mask_ext {p : W} {m : ℕ} (hm : m < 512)
    (h : ∀ x : G, m.testBit (idx x) = true ↔ p x ≠ 0) : mask p = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rcases lt_or_ge i 9 with hi|hi
  · obtain ⟨x,rfl⟩ := idx_surj hi
    exact Bool.eq_iff_iff.mpr ((hit x).trans (h x).symm)
  · have hp : 512 ≤ 2^i := Nat.pow_le_pow_right (by decide : (2:ℕ) > 0) hi
    rw [Nat.testBit_lt_two_pow ((mask_lt p).trans_le hp), Nat.testBit_lt_two_pow (hm.trans_le hp)]

theorem mask_eq_zero (p : W) : mask p = 0 ↔ p = 0 := by
  constructor
  · intro h
    funext x
    have hh := hit (p := p) x
    rw [h, Nat.zero_testBit] at hh
    simpa using hh
  rintro rfl
  exact mask_ext (by decide) (by simp)

theorem mask_add {p q : W} (hp : 0 ≤ p) (hq : 0 ≤ q) : mask (p+q) = mask p ||| mask q := by
  refine mask_ext (Nat.or_lt_two_pow (n := 9) (mask_lt p) (mask_lt q)) ?_
  intro x
  rw [Nat.testBit_or, Bool.or_eq_true, hit, hit, Pi.add_apply]
  have h₁ : 0 ≤ p x := hp x
  have h₂ : 0 ≤ q x := hq x
  exact not_and_or.symm.trans (not_congr (add_eq_zero_iff_of_nonneg h₁ h₂).symm)

theorem mask_one : mask (fun _ => 1) = 511 := by
  refine mask_ext (by decide) fun x => ?_
  rw [show 511 = (2:ℕ)^9 - 1 by decide, Nat.testBit_two_pow_sub_one]
  simp [idx_lt]

end E17.Grid
