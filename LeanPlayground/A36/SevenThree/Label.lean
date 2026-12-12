module

public import LeanPlayground.A36.SevenThree.Fourier
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum

/-! # Fourier restrictions on the three labels of a seven-row block -/

@[expose] public section

namespace A36.SevenThree

open Finset
open scoped Classical

variable {K : Type*} [Field K] {w : K}

variable [CharP K 3]

theorem constant_of_vanishing (hw : IsPrimitiveRoot w 7)
    (x : ZMod 7 → K) (h : ∀ l : ZMod 7, l ≠ 0 → ∑ r, x r * chi hw (l * r) = 0) :
    ∀ r s, x r = x s := by
  have inv (s : ZMod 7) : (∑ r, x r) = x s * 7 := by
    calc
      _ = ∑ l, (∑ r, x r * chi hw (l * r)) * chi hw (l * -s) := by
        symm
        rw [sum_eq_single 0]
        · simp
        · exact fun l _ hl => by rw [h l hl, zero_mul]
        · simp
      _ = _ := by
        simpa only [chi_mul hw] using inv7 hw x s
  have h7 : (7 : K) ≠ 0 := by
    exact_mod_cast (mt (CharP.cast_eq_zero_iff K 3 7).mp (by decide : ¬ 3 ∣ 7))
  exact fun r s => mul_right_cancel₀ h7 ((inv r).symm.trans (inv s))

/-- The transform of the column labels over the prime subfield. -/
noncomputable def Fσ (hw : IsPrimitiveRoot w 7) (σ : ZMod 7 → ZMod 3) (l : ZMod 7) : K :=
  ∑ r, (↑(σ r).val : K) * chi hw (l * r)

theorem Fσ_cube (hw : IsPrimitiveRoot w 7) (σ : ZMod 7 → ZMod 3) (i : ZMod 7) :
    Fσ hw σ (3 * i) = Fσ hw σ i ^ 3 := by
  change Fσ hw σ (3 * i) = frobenius K 3 (Fσ hw σ i)
  simp only [Fσ, map_sum, map_mul, map_natCast, frobenius_def,
    ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc]

private theorem cycle (P : ZMod 7 → Prop) (l : ZMod 7) (hl : l ≠ 0) (h : P l)
    (step : ∀ i, P i → P (3 * i)) : ∀ i : ZMod 7, i ≠ 0 → P i := by
  have hcycle : ∀ l i : ZMod 7, l ≠ 0 → i ≠ 0 →
      i = l ∨ i = 3 * l ∨ i = 3 * (3 * l) ∨ i = 3 * (3 * (3 * l)) ∨
      i = 3 * (3 * (3 * (3 * l))) ∨ i = 3 * (3 * (3 * (3 * (3 * l)))) := by decide
  intro i hi
  rcases hcycle l i hl hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h
  · exact step _ h
  · exact step _ (step _ h)
  · exact step _ (step _ (step _ h))
  · exact step _ (step _ (step _ (step _ h)))
  · exact step _ (step _ (step _ (step _ (step _ h))))

theorem labels_constant (hw : IsPrimitiveRoot w 7) (σ : ZMod 7 → ZMod 3)
    (l : ZMod 7) (hl : l ≠ 0) (h : Fσ hw σ l = 0) :
    ∀ r, σ r = σ 0 := by
  have hz := cycle (fun i => Fσ hw σ i = 0) l hl h
    (fun i hi => by rw [Fσ_cube, hi, zero_pow (by decide : (3 : ℕ) ≠ 0)])
  intro r
  apply ZMod.castHom_injective K
  rw [ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.cast_eq_val]
  exact constant_of_vanishing hw (fun i => (↑(σ i).val : K)) hz r 0

theorem Fσ_ne_zero (hw : IsPrimitiveRoot w 7) (σ : ZMod 7 → ZMod 3)
    (a : ZMod 7) (ha : a ≠ 0) (hn : ∃ r s, σ r ≠ σ s) : Fσ hw σ a ≠ 0 := by
  intro h
  obtain ⟨r, s, hrs⟩ := hn
  have he := labels_constant hw σ a ha h
  exact hrs ((he r).trans (he s).symm)

omit [CharP K 3] in
private theorem as_character (hw : IsPrimitiveRoot w 7) (a : ZMod 7) (ha : a ≠ 0)
    (x : K) (hx : x ^ 7 = 1) : ∃ c, chi hw (a * c) = x := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨i, hi, he⟩ := hw.eq_pow_of_pow_eq_one hx
  refine ⟨a⁻¹ * (i : ZMod 7), ?_⟩
  rw [mul_inv_cancel_left₀ ha]
  change w ^ (i : ZMod 7).val = x
  rwa [ZMod.val_natCast_of_lt hi]

private theorem as_signed_character (hw : IsPrimitiveRoot w 7) (a : ZMod 7) (ha : a ≠ 0)
    (x : K) (hx : x ^ 14 = 1) : ∃ (c : ZMod 7) (e : ZMod 3),
      x = ZMod.castHom (dvd_refl 3) K e * chi hw (a * c) := by
  rw [show 14 = 7 * 2 by decide, pow_mul] at hx
  rcases sq_eq_one_iff.mp hx with h|h
  · obtain ⟨c, hc⟩ := as_character hw a ha x h
    exact ⟨c, 1, by rw [map_one, one_mul, hc]⟩
  · obtain ⟨c, hc⟩ := as_character hw a ha (-x) (by rw [neg_pow, h]; norm_num)
    exact ⟨c, -1, by rw [map_neg, map_one, hc, neg_mul, one_mul, neg_neg]⟩

private theorem embed (x : ZMod 3) : ((x.val : ℕ) : K) =
    ZMod.castHom (dvd_refl 3) K x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

/-- A fourteenth root in one nonzero mode is the transform of a signed
point mass. Removing that point leaves a constant vector. -/
theorem label (hw : IsPrimitiveRoot w 7) (σ : ZMod 7 → ZMod 3)
    (a : ZMod 7) (ha : a ≠ 0) (_hn : ∃ r s, σ r ≠ σ s) (hkill : Fσ hw σ a ^ 14 = 1) :
    ∃ j : ZMod 3, 6 ≤ #{r | σ r = j} := by
  obtain ⟨c, e, he⟩ := as_signed_character hw a ha _ hkill
  let y (r : ZMod 7) := σ r - if r = c then e else 0
  have hy : Fσ hw y a = 0 := by
    have h : Fσ hw y a =
        Fσ hw σ a - ZMod.castHom (dvd_refl 3) K e * chi hw (a * c) := by
      simp only [Fσ, y, embed, map_sub, sub_mul, sum_sub_distrib]
      simp [apply_ite, ite_mul]
    rw [h, he, sub_self]
  refine ⟨y 0, le_trans ?_ (card_le_card (s := (univ : Finset (ZMod 7)).erase c) ?_)⟩
  · simp [ZMod.card]
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simpa [y, (mem_erase.mp hi).1] using labels_constant hw y a ha hy i

private theorem mirror (hw : IsPrimitiveRoot w 7) (σ : ZMod 7 → ZMod 3)
    (a : ZMod 7) (ha : a ≠ 0) (hp : Fσ hw σ a ^ 28 = 1) :
    ∀ l : ZMod 7, l ≠ 0 → Fσ hw σ l * Fσ hw σ (-l) = 1 := by
  have h := cycle (fun i => Fσ hw σ i ^ 28 = 1) a ha hp (fun i hi => by
    rw [Fσ_cube, ← pow_mul, Nat.mul_comm, pow_mul, hi, one_pow])
  intro l hl
  have he : 3 * (3 * (3 * l)) = -l := (by decide : ∀ r : ZMod 7, 3 * (3 * (3 * r)) = -r) l
  rw [← he, Fσ_cube, Fσ_cube, Fσ_cube, ← pow_mul, ← pow_mul, ← pow_succ']
  exact h l hl

private theorem moment (hw : IsPrimitiveRoot w 7) (σ : ZMod 7 → ZMod 3)
    (a : ZMod 7) (ha : a ≠ 0) (hp : Fσ hw σ a ^ 28 = 1) :
    (∑ r, σ r ^ 2) = (∑ r, σ r) ^ 2 := by
  let x (r : ZMod 7) : K := (σ r).val
  have h : ∑ l, Fσ hw σ l * Fσ hw σ (-l) = ∑ r, x r ^ 2 * 7 := by
    have inv (r) : ∑ l, Fσ hw σ l * chi hw (l * -r) = x r * 7 := by
      simpa only [chi_mul hw, Fσ, x] using inv7 hw x r
    have hneg (l) : Fσ hw σ (-l) = ∑ r, x r * chi hw (l * -r) := by
      simp only [Fσ, x, mul_neg, neg_mul]
    simp_rw [hneg, Finset.mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    simp_rw [mul_left_comm (Fσ hw σ _) (x r), ← Finset.mul_sum, inv, ← mul_assoc, sq]
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod 7)),
    sum_congr rfl (fun l hl => mirror hw σ a ha hp l (mem_erase.mp hl).1),
    sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, neg_zero,
    ← sq, ← Finset.sum_mul] at h
  have h0 : Fσ hw σ 0 = ∑ r, x r := by simp [x, Fσ]
  have h7 : (7 : K) = 1 := by
    exact_mod_cast (show ((7 : ℕ) : K) = 1 by
      rw [show (7 : ℕ) = 2 * 3 + 1 by decide, Nat.cast_add, Nat.cast_mul,
        CharP.cast_eq_zero K 3, mul_zero, zero_add, Nat.cast_one])
  have h6 : (7 - 1 : ℕ) • (1 : K) = 0 := by
    rw [show (7 - 1 : ℕ) = 2 * 3 by decide, nsmul_eq_mul, Nat.cast_mul,
      CharP.cast_eq_zero K 3, mul_zero, zero_mul]
  rw [h0, h7, mul_one, h6, zero_add] at h
  apply ZMod.castHom_injective K
  simpa only [x, embed, map_pow, map_sum] using h.symm

private theorem count_pair (σ : ZMod 7 → ZMod 3)
    (hs : (∑ r, σ r ^ 2) = (∑ r, σ r) ^ 2)
    (hσ : ∀ j, #{r : ZMod 7 | σ r = j} ≤ 3) :
    ∃ i j : ZMod 3, i ≠ j ∧ 3 ≤ #{r | σ r = i} ∧ 3 ≤ #{r | σ r = j} := by
  let C (j : ZMod 3) := #{r | σ r = j}
  have sum3 {M : Type} [AddCommMonoid M] (f : ZMod 3 → M) :
      ∑ j, f j = f 0 + f 1 + f 2 := Fin.sum_univ_three f
  have hc : C 0 + C 1 + C 2 = 7 := by
    rw [← sum3 C]
    simp only [C, card_filter]
    rw [sum_comm]
    simp [ZMod.card]
  have hv (f : ZMod 3 → ZMod 3) :
      ∑ r, f (σ r) = C 0 • f 0 + C 1 • f 1 + C 2 • f 2 := by
    rw [← sum_fiberwise univ σ, ← sum3 (fun j => C j • f j)]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_congr rfl (fun r hr => congrArg f (mem_filter.mp hr).2), sum_const]
  have hm := hv (fun v => v ^ 2)
  have hn := hv id
  simp only [id_eq] at hn
  rw [hm, hn] at hs
  have aux : ∀ a b c : Fin 4, a.val + b.val + c.val = 7 →
      a.val • (0 : ZMod 3) ^ 2 + b.val • (1 : ZMod 3) ^ 2 + c.val • (2 : ZMod 3) ^ 2 =
        (a.val • (0 : ZMod 3) + b.val • (1 : ZMod 3) + c.val • (2 : ZMod 3)) ^ 2 →
      (3 ≤ a.val ∧ 3 ≤ b.val) ∨ (3 ≤ a.val ∧ 3 ≤ c.val) ∨
        (3 ≤ b.val ∧ 3 ≤ c.val) := by decide
  rcases aux ⟨C 0, Nat.lt_succ_of_le (hσ _)⟩ ⟨C 1, Nat.lt_succ_of_le (hσ _)⟩
      ⟨C 2, Nat.lt_succ_of_le (hσ _)⟩ hc hs with h|h|h
  · exact ⟨0, 1, by decide, h⟩
  · exact ⟨0, 2, by decide, h⟩
  · exact ⟨1, 2, by decide, h⟩

/-- The product of opposite nonzero modes equals one. The second moment
identity modulo three then excludes the multiplicities two, two and three. -/
theorem label_pair (hw : IsPrimitiveRoot w 7) (σ : ZMod 7 → ZMod 3)
    (a : ZMod 7) (ha : a ≠ 0) (hp : Fσ hw σ a ^ 28 = 1)
    (hσ : ∀ j, #{r : ZMod 7 | σ r = j} ≤ 3) :
    ∃ i j : ZMod 3, i ≠ j ∧ 3 ≤ #{r | σ r = i} ∧ 3 ≤ #{r | σ r = j} :=
  count_pair σ (moment hw σ a ha hp) hσ

end A36.SevenThree
