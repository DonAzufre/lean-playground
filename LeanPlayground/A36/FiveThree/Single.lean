module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A single surviving mode in characteristic three

After shifting the surviving mode to zero, the vector is constant. The first
moment forces the transform of its column labels to vanish at one nonzero
frequency. Frobenius cycles through all four nonzero frequencies, so all
five labels would coincide, contradicting the column bound.
-/

@[expose] public section

namespace A36.FiveThree

open Finset
open scoped Classical

variable {K : Type*} [Field K] {w : K}

private theorem exp_mod (hw : IsPrimitiveRoot w 5) (k : ℕ) :
    w ^ (k % 5) = w ^ k := by rw [hw.eq_orderOf, pow_mod_orderOf]

noncomputable def chi (hw : IsPrimitiveRoot w 5) : AddChar (ZMod 5) K where
  toFun i := w ^ i.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' i j := by rw [ZMod.val_add, ← pow_add, exp_mod hw]

theorem chi_mul (hw : IsPrimitiveRoot w 5) (i j : ZMod 5) :
    chi hw (i * j) = w ^ (i.val * j.val) := by
  change w ^ (i * j).val = _
  rw [ZMod.val_mul, exp_mod hw]

theorem ortho (hw : IsPrimitiveRoot w 5) (j : ZMod 5) :
    ∑ l, chi hw (l * j) = if j = 0 then (5 : K) else 0 := by
  by_cases hj : j = 0
  · simp [hj, ZMod.card]
  rw [ite_eq_right hj]
  simp_rw [mul_comm _ j]
  change (∑ x, ((chi hw).mulShift j) x) = 0
  rw [AddChar.sum_eq_ite ((chi hw).mulShift j)]
  apply ite_eq_right
  refine AddChar.ne_zero_iff.mpr ⟨1, ?_⟩
  rw [AddChar.mulShift_apply, mul_one]
  change w ^ j.val ≠ 1
  rwa [Ne, hw.pow_eq_one_iff_dvd, Nat.dvd_iff_mod_eq_zero,
    Nat.mod_eq_of_lt j.val_lt, ZMod.val_eq_zero]

/-- Fourier inversion without dividing by the length. -/
theorem inv5 (hw : IsPrimitiveRoot w 5) (x : ZMod 5 → K) (s : ZMod 5) :
    (∑ l : ZMod 5, (∑ r, x r * w ^ (l.val * r.val)) * w ^ (l.val * (-s).val)) = x s * 5 := by
  simp_rw [← chi_mul hw, sum_mul, mul_assoc, ← AddChar.map_add_eq_mul, ← mul_add]
  rw [sum_comm]
  simp_rw [← mul_sum, ortho hw]
  simp [← sub_eq_add_neg, sub_eq_zero, mul_ite]

variable [CharP K 3]

private theorem constant_of_vanishing (hw : IsPrimitiveRoot w 5)
    (x : ZMod 5 → K) (h : ∀ l : ZMod 5, l ≠ 0 → ∑ r, x r * chi hw (l * r) = 0) :
    ∀ r s, x r = x s := by
  have inv (s : ZMod 5) : (∑ r, x r) = x s * 5 := by
    calc
      _ = ∑ l, (∑ r, x r * chi hw (l * r)) * chi hw (l * -s) := by
        symm
        rw [sum_eq_single 0]
        · simp
        · exact fun l _ hl => by rw [h l hl, zero_mul]
        · simp
      _ = _ := by
        simpa only [chi_mul hw] using inv5 hw x s
  have h5 : (5 : K) ≠ 0 := by
    exact_mod_cast (mt (CharP.cast_eq_zero_iff K 3 5).mp (by decide : ¬ 3 ∣ 5))
  exact fun r s => mul_right_cancel₀ h5 ((inv r).symm.trans (inv s))

private theorem labels_constant (hw : IsPrimitiveRoot w 5) (σ : ZMod 5 → ZMod 3)
    (l : ZMod 5) (hl : l ≠ 0) (h : ∑ r, (↑(σ r).val : K) * chi hw (l * r) = 0) :
    ∀ r, σ r = σ 0 := by
  let D (i : ZMod 5) := ∑ r, (↑(σ r).val : K) * chi hw (i * r)
  have step (i : ZMod 5) (hi : D i = 0) : D (3 * i) = 0 := by
    have he := congrArg (frobenius K 3) hi
    simp only [D, map_sum, map_mul, map_natCast, map_zero, frobenius_def,
      ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc] at he
    exact he
  have hcycle : ∀ l i : ZMod 5, l ≠ 0 → i ≠ 0 →
      i = l ∨ i = 3 * l ∨ i = 3 * (3 * l) ∨ i = 3 * (3 * (3 * l)) := by decide
  have hz (i : ZMod 5) (hi : i ≠ 0) : D i = 0 := by
    rcases hcycle l i hl hi with rfl | rfl | rfl | rfl
    · exact h
    · exact step _ h
    · exact step _ (step _ h)
    · exact step _ (step _ (step _ h))
  intro r
  apply ZMod.castHom_injective K
  rw [ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.cast_eq_val]
  exact constant_of_vanishing hw (fun i => (↑(σ i).val : K)) hz r 0

/-- An isolated frequency with more than twice the block count is impossible. -/
theorem single {d : ℕ} (hw : IsPrimitiveRoot w 5) (T : ZMod 5 → ℕ)
    (hsum : ∑ l, T l ≤ 5 * d) (x : ZMod 5 → K) (σ : ZMod 5 → ZMod 3)
    (hx : ∃ r, x r ≠ 0) (hσ : ∀ j, #{r : ZMod 5 | x r ≠ 0 ∧ σ r = j} ≤ 2)
    (h1 : ∀ l, T l ≤ d → ∑ r, (x r * (↑(σ r).val : K)) * w ^ (l.val * r.val) = 0)
    (a : ZMod 5) (ha : 2 * d < T a)
    (hkill : ∀ l, l ≠ a → ∑ r, x r * w ^ (l.val * r.val) = 0) : False := by
  classical
  let y (r : ZMod 5) := x r * chi hw (a * r)
  have hy : ∀ r s, y r = y s := by
    apply constant_of_vanishing hw
    intro l hl
    simp_rw [y, mul_assoc, ← AddChar.map_add_eq_mul, ← add_mul, chi_mul hw]
    exact hkill (a + l) (by simpa using hl)
  obtain ⟨r, hr⟩ := hx
  have hnr : y r ≠ 0 := mul_ne_zero hr (pow_ne_zero _ (hw.ne_zero (by decide)))
  obtain ⟨l, hl⟩ : ∃ l, T l ≤ d := by
    by_contra! he
    have hlt := sum_lt_sum_of_nonempty univ_nonempty (fun j _ => he j)
    exact hsum.not_gt (by simpa [ZMod.card] using hlt)
  have hla : l - a ≠ 0 := sub_ne_zero.mpr (by rintro rfl; omega)
  have hc : ∀ s, σ s = σ 0 := by
    apply labels_constant hw σ (l - a) hla
    apply (mul_eq_zero.mp (show y r * _ = 0 from ?_)).resolve_left hnr
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (h1 l hl)
    rw [hy r i, show y i = x i * chi hw (a * i) from rfl,
      mul_mul_mul_comm, ← AddChar.map_add_eq_mul, ← add_mul, add_sub_cancel, chi_mul hw]
  have hfull : univ.filter (fun s : ZMod 5 => x s ≠ 0 ∧ σ s = σ 0) = (univ : Finset (ZMod 5)) := by
    ext s
    simp only [mem_filter, mem_univ, true_and, hc s, and_true, iff_true]
    exact left_ne_zero_of_mul (show y s ≠ 0 from (hy r s) ▸ hnr)
  have h := hσ (σ 0)
  rw [hfull, card_univ, ZMod.card] at h
  omega

end A36.FiveThree
