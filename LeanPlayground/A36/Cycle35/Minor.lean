module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Tactic.Ring

/-!
# Eliminating rows using the five-point Fourier matrix

Over any field admitting a primitive fifth root of unity, every square
minor of the five-point Fourier matrix is nonsingular. For sizes one and two, use injectivity of the
character. Fourier inversion reduces every larger size to these cases.
Consequently a nonzero vector on `m + 1` specified rows killing `m` modes
exists and has no zero entries on those rows.
-/

@[expose] public section

namespace A36.Cycle35

open Finset

variable {K : Type*} [Field K] {w : K}

private noncomputable def e (w : K) (i : ZMod 5) : K := w ^ i.val

private lemma pow_mod (hw : IsPrimitiveRoot w 5) (k : ℕ) :
    w ^ (k % 5) = w ^ k := by rw [hw.eq_orderOf, pow_mod_orderOf]

private lemma e_add (hw : IsPrimitiveRoot w 5) (i j : ZMod 5) :
    e w (i + j) = e w i * e w j := by
  unfold e
  rw [ZMod.val_add, ← pow_add, pow_mod hw]

private lemma e_mul (hw : IsPrimitiveRoot w 5) (i j : ZMod 5) :
    e w (i * j) = w ^ (i.val * j.val) := by
  rw [e, ZMod.val_mul, pow_mod hw]

private lemma e_inj (hw : IsPrimitiveRoot w 5) : Function.Injective (e w) := by
  intro i j h
  exact ZMod.val_injective 5 (hw.pow_inj i.val_lt j.val_lt h)

private noncomputable def dft (w : K) (f : ZMod 5 → K) (l : ZMod 5) : K :=
  ∑ i, f i * e w (i * l)

private lemma orthogonal (hw : IsPrimitiveRoot w 5) (j : ZMod 5) :
    (∑ i : ZMod 5, e w (j * i)) = if j = 0 then 5 else 0 := by
  by_cases hj : j = 0
  · simp [hj, e, ZMod.card]
  rw [ite_eq_right hj]
  have h : (∑ i : ZMod 5, e w (j * i)) * e w j = ∑ i : ZMod 5, e w (j * i) := by
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => ?_
    change e w (j * i) * e w j = e w (j * (i + 1))
    rw [mul_add, mul_one, e_add hw]
  by_contra hne
  apply hj
  apply e_inj hw
  apply mul_left_cancel₀ hne
  simpa [e] using h

private lemma dft_twice (hw : IsPrimitiveRoot w 5) (f : ZMod 5 → K) (j : ZMod 5) :
    dft w (dft w f) j = f (-j) * 5 := by
  have hexp (i l : ZMod 5) : i * l + l * j = (i + j) * l := by ring
  simp_rw [dft, Finset.sum_mul, mul_assoc, ← e_add hw, hexp]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, orthogonal hw]
  simp [add_eq_zero_iff_eq_neg, mul_ite]

/-- One- and two-row submatrices have full column rank. -/
private lemma small_kernel (hw : IsPrimitiveRoot w 5) {f : ZMod 5 → K}
    (I J : Finset (ZMod 5)) (hs : I.card ≤ 2) (hle : I.card ≤ J.card)
    (hf : ∀ i ∉ I, f i = 0) (hz : ∀ j ∈ J, dft w f j = 0) : f = 0 := by
  have hsum (j : ZMod 5) : dft w f j = ∑ i ∈ I, f i * e w (i * j) := by
    exact (sum_subset (subset_univ I) (fun i _ hi => by rw [hf i hi, zero_mul])).symm
  have hn (j : ZMod 5) : e w j ≠ 0 := pow_ne_zero _ (hw.ne_zero (by decide))
  rcases (by omega : I.card = 0 ∨ I.card = 1 ∨ I.card = 2) with h | h | h
  · exact funext fun i => hf i (by simp [card_eq_zero.mp h])
  · obtain ⟨i, hi⟩ := card_eq_one.mp h
    obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < J.card)
    have he := hz j hj
    rw [hsum, hi, sum_singleton] at he
    funext r
    by_cases hr : r = i
    · subst r
      exact (mul_eq_zero.mp he).resolve_right (hn _)
    exact hf r (by simp [hi, hr])
  · obtain ⟨a, b, hab, hi⟩ := card_eq_two.mp h
    obtain ⟨j, k, hj, hk, hjk⟩ := one_lt_card_iff.mp (by omega : 1 < J.card)
    have line (l : ZMod 5) (hl : l ∈ J) : f a * e w (a * l) = -(f b * e w (b * l)) := by
      have he := hz l hl
      rw [hsum, hi, sum_pair hab] at he
      exact add_eq_zero_iff_eq_neg.mp he
    have ha : f a = 0 := by
      by_contra hne
      apply hjk
      let : Fact (Nat.Prime 5) := ⟨by decide⟩
      apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
      apply sub_eq_zero.mp
      rw [show (a - b) * j - (a - b) * k = a * j + b * k - (a * k + b * j) by ring]
      have cross : f a * (e w (a * j) * e w (b * k)) =
          f a * (e w (a * k) * e w (b * j)) := by
        rw [← mul_assoc, line j hj, ← mul_assoc, line k hk]
        ring
      rw [← e_add hw, ← e_add hw] at cross
      have he := e_inj hw (mul_left_cancel₀ hne cross)
      exact sub_eq_zero.mpr he
    have hb := line j hj
    rw [ha, zero_mul, eq_comm, neg_eq_zero] at hb
    have hb0 := (mul_eq_zero.mp hb).resolve_right (hn _)
    funext i
    by_cases hm : i ∈ I
    · rw [hi, mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl <;> assumption
    exact hf i hm

/-- Inversion handles the complementary minor when the input has at least three rows. -/
private lemma kernel (hw : IsPrimitiveRoot w 5) {f : ZMod 5 → K}
    (I J : Finset (ZMod 5)) (hle : I.card ≤ J.card)
    (hf : ∀ i ∉ I, f i = 0) (hz : ∀ j ∈ J, dft w f j = 0) : f = 0 := by
  by_cases hs : I.card ≤ 2
  · exact small_kernel hw I J hs hle hf hz
  have hF : dft w f = 0 := by
    apply small_kernel hw Jᶜ (Iᶜ.image (fun j => -j))
    · rw [card_compl, ZMod.card]
      omega
    · rw [card_image_of_injective _ neg_injective, card_compl, card_compl]
      omega
    · intro j hj
      exact hz j (by simpa using hj)
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      rw [dft_twice hw, neg_neg, hf i (mem_compl.mp hi), zero_mul]
  have h5 : (5 : K) ≠ 0 := by
    exact_mod_cast hw.neZero'.out
  funext i
  have h := dft_twice hw f (-i)
  rw [hF, neg_neg] at h
  have hz0 : dft w 0 (-i) = 0 := by simp [dft]
  rw [hz0, eq_comm] at h
  exact (mul_eq_zero.mp h).resolve_right h5

/-- A prescribed set of rows can kill any one fewer Fourier modes, with all
row coefficients nonzero. -/
theorem exists_exact (hw : IsPrimitiveRoot w 5) (I J : Finset (ZMod 5))
    (h : I.card = J.card + 1) :
    ∃ c : ZMod 5 → K, (∀ r, c r ≠ 0 ↔ r ∈ I) ∧
      ∀ l ∈ J, ∑ r, c r * w ^ (r.val * l.val) = 0 := by
  let extend (x : I → K) (i : ZMod 5) := if hi : i ∈ I then x ⟨i, hi⟩ else 0
  let L : (I → K) →ₗ[K] (J → K) :=
    { toFun := fun x l => dft w (extend x) l.val
      map_add' := by
        intro x y
        funext l
        simp only [Pi.add_apply, dft, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ I <;> simp [extend, hi, add_mul]
      map_smul' := by
        intro a x
        funext l
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, dft, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ I <;> simp [extend, hi, mul_assoc] }
  have hni : ¬ Function.Injective L := by
    intro hin
    have hd := LinearMap.finrank_le_finrank_of_injective hin
    rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at hd
    omega
  rw [injective_iff_map_eq_zero] at hni
  push Not at hni
  obtain ⟨x, hx, hx0⟩ := hni
  have nz : extend x ≠ 0 := by
    intro he
    apply hx0
    funext i
    simpa [extend, i.property] using congrFun he i.val
  have hz (l : ZMod 5) (hl : l ∈ J) : dft w (extend x) l = 0 := congrFun hx ⟨l, hl⟩
  refine ⟨extend x, fun r => ⟨fun hn => ?_, fun hr he => ?_⟩, ?_⟩
  · by_contra hr
    exact hn (by simp [extend, hr])
  · apply nz
    apply kernel hw (I.erase r) J
    · rw [card_erase_of_mem hr]
      omega
    · intro i hi
      by_cases hir : i = r
      · exact hir ▸ he
      have hi' : i ∉ I := fun him => hi (mem_erase.mpr ⟨hir, him⟩)
      simp [extend, hi']
    exact hz
  · simpa only [dft, e_mul hw] using hz

/-- Negative frequencies in the same elimination statement. -/
theorem exists_exact_neg (hw : IsPrimitiveRoot w 5) (I J : Finset (ZMod 5))
    (h : I.card = J.card + 1) :
    ∃ c : ZMod 5 → K, (∀ r, c r ≠ 0 ↔ r ∈ I) ∧
      ∀ l ∈ J, ∑ r, c r * w ^ (l.val * (-r).val) = 0 := by
  obtain ⟨c, hc, hz⟩ := exists_exact hw I (J.image (fun j => -j))
    (by rw [card_image_of_injective _ neg_injective]; exact h)
  refine ⟨c, hc, fun l hl => ?_⟩
  have he := hz (-l) (mem_image_of_mem _ hl)
  have hpow (r : ZMod 5) : w ^ (r.val * (-l).val) = w ^ (l.val * (-r).val) := by
    rw [← e_mul hw, ← e_mul hw, mul_neg, mul_neg, mul_comm]
  simpa only [hpow] using he

/-- The same combination cannot kill an additional mode, by nonsingularity
of the square minor obtained by appending it. -/
theorem exists_exact_neg_full (hw : IsPrimitiveRoot w 5) (I J : Finset (ZMod 5))
    (h : I.card = J.card + 1) :
    ∃ c : ZMod 5 → K, (∀ r, c r ≠ 0 ↔ r ∈ I) ∧
      ∀ l : ZMod 5, (∑ r, c r * w ^ (l.val * (-r).val)) = 0 ↔ l ∈ J := by
  obtain ⟨c, hc, hz⟩ := exists_exact_neg hw I J h
  refine ⟨c, hc, fun l => ⟨fun hl => ?_, hz l⟩⟩
  by_contra he
  have hzero : c = 0 := by
    apply kernel hw I ((insert l J).image (fun i => -i))
    · rw [card_image_of_injective _ neg_injective, card_insert_of_notMem he, h]
    · exact fun r hr => not_ne_iff.mp (fun hn => hr ((hc r).mp hn))
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      have hd : (∑ r, c r * w ^ (j.val * (-r).val)) = 0 := by
        rcases mem_insert.mp hj with rfl | hj
        · exact hl
        exact hz j hj
      have hpow (r : ZMod 5) : e w (r * -j) = w ^ (j.val * (-r).val) := by
        rw [← e_mul hw, mul_neg, mul_neg, mul_comm]
      simpa only [dft, hpow] using hd
  obtain ⟨r, hr⟩ := card_pos.mp (show 0 < I.card by omega)
  exact (hc r).mpr hr (congrFun hzero r)

end A36.Cycle35
