module

public import LeanPlayground.A36.SevenThree.Label
public import LeanPlayground.A36.SevenThree.Minor
public import LeanPlayground.A36.SevenThree.Mode
import Mathlib.Tactic.Ring

/-!
# The forced frequencies of a seven-by-three block

When only the opposite modes `a` and `-a` can exceed twice the block
count, the first moment gives equations for the transform of the
column labels. Frobenius relates its entries by cubing. A vanishing
moment at `3a` would force six equal labels. Vanishing at `2a` forces
all rows to be occupied, with three entries in each of two columns.
-/

@[expose] public section

namespace A36.SevenThree

open Finset
open scoped Classical

variable {K : Type*} [Field K] [CharP K 3] {w : K}

private theorem seven_ne_zero : (7 : K) ≠ 0 := by
  exact_mod_cast (mt (CharP.cast_eq_zero_iff K 3 7).mp (by decide : ¬ 3 ∣ 7))

omit [CharP K 3] in
private theorem two_terms (hw : IsPrimitiveRoot w 7) (x : ZMod 7 → K)
    (a : ZMod 7) (ha : a ≠ 0)
    (h0 : ∀ l, l ≠ a → l ≠ -a → ∑ r, x r * w ^ (l.val * r.val) = 0) :
    ∃ A B : K, ∀ r, x r * 7 = A * chi hw (-a * r) + B * chi hw (a * r) := by
  let F := fun l : ZMod 7 => ∑ r, x r * w ^ (l.val * r.val)
  have hne : a ≠ -a := (by decide : ∀ i : ZMod 7, i ≠ 0 → i ≠ -i) a ha
  refine ⟨F a, F (-a), fun r => ?_⟩
  rw [← inv7 hw x r]
  change ∑ l, F l * w ^ (l.val * (-r).val) = _
  rw [← sum_subset (subset_univ ({a,-a} : Finset (ZMod 7))) (f := fun l =>
    F l * w ^ (l.val * (-r).val)) ?_, sum_pair hne]
  · simp only [← chi_mul hw, neg_mul, mul_neg, neg_neg]
  intro l _ hl
  simp only [mem_insert, mem_singleton, not_or] at hl
  exact mul_eq_zero_of_left (h0 _ hl.1 hl.2) _

omit [CharP K 3] in
private theorem first_moment (hw : IsPrimitiveRoot w 7)
    (x : ZMod 7 → K) (σ : ZMod 7 → ZMod 3) (a : ZMod 7) (A B : K)
    (hx : ∀ r, x r * 7 = A * chi hw (-a * r) + B * chi hw (a * r)) (l : ZMod 7)
    (h1 : ∑ r, (x r * (↑(σ r).val : K)) * w ^ (l.val * r.val) = 0) :
    A * Fσ hw σ (l - a) + B * Fσ hw σ (l + a) = 0 := by
  rw [← mul_zero (7 : K), ← h1]
  simp only [Fσ, mul_sum, ← sum_add_distrib, ← chi_mul hw]
  refine sum_congr rfl fun r _ => ?_
  rw [sub_eq_add_neg, add_mul, add_mul, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  have h := hx r
  calc
    _ = (A * chi hw (-a * r) + B * chi hw (a * r)) * (↑(σ r).val : K) * chi hw (l * r) := by ring
    _ = _ := by rw [← h]; ring

omit [CharP K 3] in
private theorem label_bound (x : ZMod 7 → K) (σ : ZMod 7 → ZMod 3)
    (hwgt : 5 ≤ weight x) (hσ : ∀ j, #{r : ZMod 7 | x r ≠ 0 ∧ σ r = j} ≤ 3)
    (j : ZMod 3) : #{r | σ r = j} < 6 := by
  have h1 := card_filter_add_card_filter_not (s := univ) (fun r => σ r = j)
  rw [card_univ, ZMod.card] at h1
  have h2 := card_filter_add_card_filter_not (s := univ.filter fun r => x r ≠ 0)
    (fun r => σ r = j)
  rw [filter_filter, filter_filter] at h2
  have h3 : #{r | x r ≠ 0 ∧ ¬ σ r = j} ≤ #{r | ¬ σ r = j} :=
    card_le_card fun _ hr => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2.2⟩
  unfold weight at hwgt
  have := hσ j
  omega

/-- Frobenius on the six nonzero frequencies. -/
private theorem powers (hw : IsPrimitiveRoot w 7) (σ : ZMod 7 → ZMod 3) (a : ZMod 7)
    (hD : Fσ hw σ a ≠ 0) :
    Fσ hw σ (-a) = Fσ hw σ a ^ 27 ∧ Fσ hw σ (2*a) = Fσ hw σ a ^ 9 ∧
    Fσ hw σ (4*a) = Fσ hw σ a ^ 81 ∧ Fσ hw σ a ^ 728 = 1 := by
  let D := Fσ hw σ a
  have h2 : Fσ hw σ (2*a) = D ^ 9 := by
    rw [show 2*a = 3*(3*a) from (by decide : ∀ i : ZMod 7, 2*i = 3*(3*i)) a,
      Fσ_cube, Fσ_cube, ← pow_mul]
  have h3 : Fσ hw σ (-a) = D ^ 27 := by
    rw [show -a = 3*(2*a) from (by decide : ∀ i : ZMod 7, -i = 3*(2*i)) a,
      Fσ_cube, h2, ← pow_mul]
  have h4 : Fσ hw σ (4*a) = D ^ 81 := by
    rw [show 4*a = 3*(-a) from (by decide : ∀ i : ZMod 7, 4*i = 3*(-i)) a,
      Fσ_cube, h3, ← pow_mul]
  have h6 : D = D ^ 729 := by
    change Fσ hw σ a = _
    conv_lhs => rw [show a = 3*(3*(4*a)) from (by decide : ∀ i : ZMod 7, i = 3*(3*(4*i))) a]
    rw [Fσ_cube, Fσ_cube, h4, ← pow_mul, ← pow_mul]
  exact ⟨h3, h2, h4, mul_right_cancel₀ hD (by rw [one_mul, ← pow_succ]; exact h6.symm)⟩

/-- The zero-frequency equation determines the ratio of the two surviving
coefficients. The two other candidate low frequencies give incompatible
power identities unless the low pair is `±2a`. -/
private theorem forced_pair {d : ℕ} (hw : IsPrimitiveRoot w 7)
    (T : ZMod 7 → ℕ) (x : ZMod 7 → K) (σ : ZMod 7 → ZMod 3)
    (hx : ∃ r, x r ≠ 0) (hσ : ∀ j, #{r : ZMod 7 | x r ≠ 0 ∧ σ r = j} ≤ 3)
    (h1 : ∀ l, T l ≤ d → ∑ r, (x r * (↑(σ r).val : K)) * w ^ (l.val * r.val) = 0)
    (a : ZMod 7) (ha : a ≠ 0)
    (h0 : ∀ l, l ≠ a → l ≠ -a → ∑ r, x r * w ^ (l.val * r.val) = 0)
    (hT0 : T 0 ≤ d) (hor : T (2*a) ≤ d ∨ T (3*a) ≤ d) :
    d < T (3*a) ∧ Fσ hw σ a ^ 28 = 1 ∧ ∀ r, x r ≠ 0 := by
  have hwgt : 5 ≤ weight x := by
    refine (minor hw x ?_).resolve_left (not_forall.mpr hx)
    refine (card_le_card (t := {a, -a}) ?_).trans ?_
    · intro l hl
      by_contra hn
      simp only [mem_insert, mem_singleton, not_or] at hn
      exact (mem_filter.mp hl).2 (h0 _ hn.1 hn.2)
    · rw [card_pair ((by decide : ∀ i : ZMod 7, i ≠ 0 → i ≠ -i) _ ha)]
      decide
  have hbound := label_bound x σ hwgt hσ
  have hn : ∃ r s, σ r ≠ σ s := by
    by_contra! he
    have h := hbound (σ 0)
    simp [fun i => he i 0, ZMod.card] at h
  let D := Fσ hw σ a
  have hD : D ≠ 0 := Fσ_ne_zero hw σ a ha hn
  have h14 : D ^ 14 ≠ 1 := by
    intro h
    obtain ⟨j, hj⟩ := label hw σ a ha hn h
    exact (hbound j).not_ge hj
  obtain ⟨hneg, htwo, hfour, h728⟩ := powers hw σ a hD
  obtain ⟨A, B, hrepr⟩ := two_terms hw x a ha h0
  have he (l : ZMod 7) (hl : T l ≤ d) :=
    first_moment hw x σ a A B hrepr l (h1 l hl)
  have hB : B = -(A * D ^ 26) := by
    have e := he 0 hT0
    rw [zero_sub, zero_add, hneg] at e
    apply mul_right_cancel₀ hD
    rw [neg_mul, mul_assoc, ← pow_succ]
    exact eq_neg_of_add_eq_zero_right e
  have hA : A ≠ 0 := by
    rintro rfl
    obtain ⟨r, hr⟩ := hx
    apply mul_ne_zero hr (seven_ne_zero (K := K))
    simp [hrepr, hB]
  have ratio (l : ZMod 7) (hl : T l ≤ d) : Fσ hw σ (l-a) = D ^ 26 * Fσ hw σ (l+a) := by
    have e := he l hl
    rw [hB, neg_mul, ← sub_eq_add_neg, sub_eq_zero, mul_assoc] at e
    exact mul_left_cancel₀ hA e
  have h3 : d < T (3*a) := by
    by_contra! h
    have e := ratio (3*a) h
    rw [show 3*a-a = 2*a by ring, show 3*a+a = 4*a by ring, htwo, hfour] at e
    change D ^ 9 = D ^ 26 * D ^ 81 at e
    have h98 : D ^ 98 = 1 := by
      apply mul_left_cancel₀ (pow_ne_zero 9 hD)
      rw [mul_one, ← pow_add]
      rw [← pow_add] at e
      exact e.symm
    have h42 : D ^ 42 = 1 := by
      change D ^ 728 = 1 at h728
      rwa [show 728 = 98 * 7 + 42 by decide, pow_add, pow_mul, h98, one_pow, one_mul] at h728
    exact h14 (by
      rwa [show 98 = 42 * 2 + 14 by decide, pow_add, pow_mul, h42, one_pow, one_mul] at h98)
  have h28 : D ^ 28 = 1 := by
    have e := ratio (2*a) (hor.resolve_right h3.not_ge)
    rw [show 2*a-a = a by ring, show 2*a+a = 3*a by ring, Fσ_cube] at e
    change D = D ^ 26 * D ^ 3 at e
    apply mul_right_cancel₀ hD
    rw [one_mul, ← pow_succ]
    rw [← pow_add] at e
    exact e.symm
  refine ⟨h3, h28, ?_⟩
  intro r hr
  have e := hrepr r
  rw [hr, zero_mul, hB, neg_mul (A * D ^ 26), ← sub_eq_add_neg, eq_comm, sub_eq_zero, mul_assoc] at e
  have eqpow := congrArg (fun z => z ^ 7) (mul_left_cancel₀ hA e)
  have hroot (i : ZMod 7) : chi hw i ^ 7 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  change chi hw _ ^ 7 = (D ^ 26 * chi hw _) ^ 7 at eqpow
  rw [hroot, mul_pow, hroot, mul_one, ← pow_mul, show 26 * 7 = 28 * 6 + 14 by decide,
    pow_add, pow_mul, h28, one_pow, one_mul] at eqpow
  exact h14 eqpow.symm

/-- Every nonempty block forces both a specific pair of large frequencies
and two columns containing three nonzero entries each. -/
theorem constraint {d : ℕ} (hw : IsPrimitiveRoot w 7)
    (T : ZMod 7 → ℕ) (hsym : ∀ l, T (-l) = T l) (hsum : ∑ l, T l ≤ 7 * d)
    (x : ZMod 7 → K) (σ : ZMod 7 → ZMod 3)
    (hx : ∃ r, x r ≠ 0) (hσ : ∀ j, #{r : ZMod 7 | x r ≠ 0 ∧ σ r = j} ≤ 3)
    (h0 : ∀ l, T l ≤ 2 * d → ∑ r, x r * w ^ (l.val * r.val) = 0)
    (h1 : ∀ l, T l ≤ d → ∑ r, (x r * (↑(σ r).val : K)) * w ^ (l.val * r.val) = 0) :
    (∃ a : ZMod 7, a ≠ 0 ∧ 2*d < T a ∧ d < T (3*a)) ∧
      ∃ i j : ZMod 3, i ≠ j ∧ 3 ≤ #{r : ZMod 7 | x r ≠ 0 ∧ σ r = i} ∧
        3 ≤ #{r : ZMod 7 | x r ≠ 0 ∧ σ r = j} := by
  obtain ⟨a, ha, ht, hh, ht0, hor⟩ := mode hw T hsym hsum x σ hx hσ h0 h1
  obtain ⟨h3, h28, hall⟩ := forced_pair hw T x σ hx hσ h1 a ha
    (fun l h h' => h0 _ (hh l h h')) ht0 hor
  refine ⟨⟨a, ha, ht, h3⟩, ?_⟩
  have counts (j : ZMod 3) : #{r : ZMod 7 | x r ≠ 0 ∧ σ r = j} = #{r | σ r = j} := by
    apply congrArg Finset.card
    ext r
    simp [hall]
  simp_rw [counts] at hσ ⊢
  exact label_pair hw σ a ha h28 hσ

end A36.SevenThree
