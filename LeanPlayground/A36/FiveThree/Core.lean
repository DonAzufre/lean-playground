module

public import LeanPlayground.A36.FiveThree.Single
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Two moments on a five-by-three block

The zeroth moment is the vector of row sums. Frequencies of size
at most `2 * d` vanish on it. If two frequencies exceed that threshold,
all other frequencies have size at most `d`, and vanish even on the row
sums weighted by the column index. A linear combination of these two
vectors therefore has at most two Fourier modes. Its values at two
distinct rows determine it uniquely.
-/

@[expose] public section

namespace A36.FiveThree

open Finset
open scoped Classical

variable {K : Type*} [Field K] [CharP K 3] {w : K}

private theorem five_ne_zero : (5 : K) ≠ 0 := by
  exact_mod_cast (mt (CharP.cast_eq_zero_iff K 3 5).mp (by decide : ¬ 3 ∣ 5))

/-- Two distinct rows determine a linear combination of two different characters. -/
private theorem two_modes (hw : IsPrimitiveRoot w 5) {a b : ZMod 5} (hab : a ≠ b)
    (x : ZMod 5 → K)
    (hkill : ∀ l, l ≠ a → l ≠ b → ∑ r, x r * w ^ (l.val * r.val) = 0)
    {i j : ZMod 5} (hij : i ≠ j) (hi : x i = 0) (hj : x j = 0) :
    ∀ r, x r = 0 := by
  let F (l : ZMod 5) := ∑ r, x r * w ^ (l.val * r.val)
  have line (s : ZMod 5) :
      F a * chi hw (a * -s) + F b * chi hw (b * -s) = x s * 5 := by
    rw [← inv5 hw x s, chi_mul, chi_mul]
    change F a * _ + F b * _ = ∑ l : ZMod 5, F l * w ^ (l.val * (-s).val)
    rw [← sum_subset (subset_univ ({a, b} : Finset (ZMod 5))) (f := fun l =>
      F l * w ^ (l.val * (-s).val)) ?_, sum_pair hab]
    intro l _ hl
    simp only [mem_insert, mem_singleton, not_or] at hl
    exact mul_eq_zero_of_left (hkill l hl.1 hl.2) _
  have ratio (s : ZMod 5) (hs : x s = 0) :
      F a * chi hw ((a - b) * -s) = -F b := by
    have he := line s
    rw [hs, zero_mul] at he
    have hm := congrArg (fun z => z * chi hw (-b * -s)) (add_eq_zero_iff_eq_neg.mp he)
    simpa only [neg_mul (F b * _), mul_assoc, ← AddChar.map_add_eq_mul, ← add_mul,
      add_neg_cancel, zero_mul, AddChar.map_zero_eq_one, mul_one, sub_eq_add_neg] using hm
  have ha : F a = 0 := by
    by_contra h
    have he := mul_left_cancel₀ h ((ratio i hi).trans (ratio j hj).symm)
    have hinj : Function.Injective (chi hw) := by
      intro u v huv
      exact ZMod.val_injective 5 (hw.pow_inj u.val_lt v.val_lt huv)
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    exact hij (neg_injective (mul_left_cancel₀ (sub_ne_zero.mpr hab) (hinj he)))
  have hb := ratio i hi
  rw [ha, zero_mul, eq_comm, neg_eq_zero] at hb
  intro r
  have h := line r
  rw [ha, hb, zero_mul, zero_mul, add_zero, eq_comm] at h
  exact (mul_eq_zero.mp h).resolve_right five_ne_zero

/-- The row sums and the column-weighted row sums cannot obey both
vanishing bounds within a total Fourier support of size `5 * d`. -/
theorem impossible {d : ℕ} (hw : IsPrimitiveRoot w 5) (T : ZMod 5 → ℕ)
    (hsum : ∑ l, T l ≤ 5 * d) (x : ZMod 5 → K) (σ : ZMod 5 → ZMod 3)
    (hx : ∃ r, x r ≠ 0) (hσ : ∀ j, #{r : ZMod 5 | x r ≠ 0 ∧ σ r = j} ≤ 2)
    (h0 : ∀ l, T l ≤ 2 * d → ∑ r, x r * w ^ (l.val * r.val) = 0)
    (h1 : ∀ l, T l ≤ d → ∑ r, (x r * (↑(σ r).val : K)) * w ^ (l.val * r.val) = 0) :
    False := by
  obtain ⟨a, ha⟩ : ∃ a, 2 * d < T a := by
    by_contra! h
    obtain ⟨r, hr⟩ := hx
    have he := inv5 hw x r
    simp only [fun l => h0 l (h l), zero_mul, sum_const_zero] at he
    exact (mul_ne_zero hr five_ne_zero) he.symm
  by_cases h : ∃ b, a ≠ b ∧ 2 * d < T b
  case neg =>
    refine single hw T hsum x σ hx hσ h1 a ha (fun l hl => h0 l ?_)
    exact le_of_not_gt (fun hlt => h ⟨l, hl.symm, hlt⟩)
  obtain ⟨b, hab, hb⟩ := h
  have small (l : ZMod 5) (hla : l ≠ a) (hlb : l ≠ b) : T l ≤ d := by
    have htotal : ∑ i ∈ ({l, a, b} : Finset (ZMod 5)), T i ≤ 5 * d :=
      (sum_le_sum_of_subset (subset_univ _)).trans hsum
    rw [sum_insert (by simp [hla, hlb]), sum_pair hab] at htotal
    omega
  have hxkill (l : ZMod 5) (hla : l ≠ a) (hlb : l ≠ b) :
      ∑ r, x r * w ^ (l.val * r.val) = 0 := h0 l (by have := small l hla hlb; omega)
  -- Two rows have the same column label. Eliminate that label to obtain two zeros.
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt σ
    (by simp [ZMod.card])
  let z (r : ZMod 5) := x r * (↑(σ r).val : K) - x r * (↑(σ i).val : K)
  have hz : ∀ r, z r = 0 := by
    refine two_modes hw hab z ?_ hij (by simp [z]) (by simp [z, heq])
    intro l hla hlb
    simp only [z, sub_mul, sum_sub_distrib, h1 l (small l hla hlb)]
    simp_rw [mul_right_comm (x _) (↑(σ i).val : K), ← sum_mul, hxkill l hla hlb,
      zero_mul, sub_zero]
  have hs (r : ZMod 5) (hr : x r ≠ 0) : σ r = σ i := by
    apply ZMod.val_injective 3
    apply CharP.natCast_injOn_Iio K 3 (σ r).val_lt (σ i).val_lt
    exact mul_left_cancel₀ hr (sub_eq_zero.mp (hz r))
  -- Hence at most two rows can be nonzero. Apply uniqueness again to the row sums.
  let S : Finset (ZMod 5) := {r : ZMod 5 | x r ≠ 0 ∧ σ r = σ i}
  have hS : 1 < (Sᶜ : Finset (ZMod 5)).card := by
    rw [card_compl, ZMod.card]
    have hle : S.card ≤ 2 := hσ _
    omega
  have outside (r) (hr : r ∈ Sᶜ) : x r = 0 := by
    by_contra hn
    exact mem_compl.mp hr (mem_filter.mpr ⟨mem_univ _, hn, hs r hn⟩)
  obtain ⟨u, v, hu, hv, huv⟩ := one_lt_card_iff.mp hS
  obtain ⟨r, hr⟩ := hx
  exact hr (two_modes hw hab x hxkill huv (outside u hu) (outside v hv) r)

end A36.FiveThree
