module

public import LeanPlayground.A36.Cycle65.Gauss
public import LeanPlayground.A36.Cycle65.Independent
public import LeanPlayground.A36.ThreePrime.Collapse

/-!
# The two odd slices are related by a quadratic character

Multiplication by the quadratic character in physical coordinates becomes
convolution in frequency coordinates. The diagonal coefficient contains a
Gauss sum, hence vanishes upon reduction modulo thirteen.
-/

@[expose] public section

namespace A36.Cycle65

open Finset ThreePrime FiveThree IsLocalRing

variable {K : Type} [Field K] [CharZero K] {w u : K}

private theorem diagonal (hu : IsPrimitiveRoot u 13)
    (A B : K) (ha : ∀ V : ValuationSubring K, A ∈ V)
    (hb : B = 5 ∨ B = -5) :
    ∃ (V : ValuationSubring K) (d : V), CharP (ResidueField V) 13 ∧ residue V d = 0 ∧
      (d : K) * B = gauss u * A := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨V, hV⟩ := residue_char (p := 13) K
  obtain ⟨t, ht, ht0⟩ := gauss_reduce V hu
  let a : V := ⟨A, ha V⟩
  have h5 : IsUnit (5 : V) := by
    rw [← residue_ne_zero_iff_isUnit, map_ofNat]
    exact_mod_cast (mt (CharP.cast_eq_zero_iff (ResidueField V) 13 5).mp (by decide))
  obtain ⟨b, hb', hb0⟩ : ∃ b : V, (b : K) = B ∧ IsUnit b := by
    rcases hb with rfl | rfl
    · exact ⟨5, map_ofNat V.subtype 5, h5⟩
    · exact ⟨-5, (map_neg V.subtype _).trans (congrArg Neg.neg (map_ofNat V.subtype 5)), h5.neg⟩
  obtain ⟨c, hc⟩ := hb0.exists_left_inv
  refine ⟨V, t*a*c, hV, by rw [map_mul, map_mul, ht0, zero_mul, zero_mul], ?_⟩
  rw [← hb', ← ht]
  change V.subtype (t*a*c) * V.subtype b = V.subtype t * V.subtype a
  rw [← map_mul, mul_assoc, hc, mul_one, map_mul]

private theorem relation_of_identity (hu : IsPrimitiveRoot u 13)
    (X Y : ZMod 13 → K) (A B C : K)
    (ha : ∀ V : ValuationSubring K, A ∈ V) (hb : B = 5 ∨ B = -5) (hc : C ≠ 0)
    (h : ∀ j, C * X j = (A + B * (qrSign j : K)) * Y j) :
    ∃ (V : ValuationSubring K) (d : V), CharP (ResidueField V) 13 ∧ residue V d = 0 ∧
      ∀ i : ZMod 13, (∑ k, X k * u ^ (i.val*k.val)) = 0 ↔
        (d : K) * (∑ k, Y k * u ^ (i.val*k.val)) +
          ∑ j, (qrSign (i-j) : K) * (∑ k, Y k * u ^ (j.val*k.val)) = 0 := by
  obtain ⟨V, d, hV, hd, he⟩ := diagonal hu A B ha hb
  refine ⟨V, d, hV, hd, fun i => ?_⟩
  have hB : B ≠ 0 := by rcases hb with rfl | rfl <;> norm_num
  have hC := mul_ne_zero (gauss_ne hu) hc
  rw [conv_gauss hu, ← mul_eq_zero_iff_right hC, ← mul_eq_zero_iff_right hB (a := _ + _)]
  apply iff_of_eq
  congr 1
  rw [mul_comm _ (gauss u * C), mul_comm _ B, mul_add]
  simp only [Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc (gauss u), ← mul_assoc C, h j]
  linear_combination -(Y j * u ^ (i.val*j.val)) * he

omit [CharZero K] in
private theorem slice_odd (hu : IsPrimitiveRoot u 13)
    (F : ZMod 5 → ZMod 13 → K) (hsym : ∀ r j, F (-r) (-j) = F r j)
    (hodd : ∀ r j, F (-r) j = -F r j) (l : ZMod 5) (i : ZMod 13) :
    freq w u F l (-i) = -freq w u F l i := by
  unfold freq
  rw [← sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun j => ?_
  have hp : u ^ ((-i).val*j.val) = u ^ (i.val*(-j).val) := by
    have eq (a b : ZMod 13) : u ^ (a.val*b.val) = u ^ (a*b).val := by
      have e (k : ℕ) : u ^ (k % 13) = u ^ k := by rw [hu.eq_orderOf, pow_mod_orderOf]
      rw [ZMod.val_mul, e]
    rw [eq, eq i, neg_mul, mul_neg]
  have hf (r : ZMod 5) : F r (-j) = -F r j := by
    simpa [hodd] using congrArg Neg.neg (hsym r j)
  simp only [Equiv.neg_apply, hf, neg_mul, sum_neg_distrib, neg_neg, hp]

private theorem two_rows (hw : IsPrimitiveRoot w 5) (f : ZMod 5 → K)
    (hf : ∀ r, f (-r) = -f r) (l : ZMod 5) :
    ∑ r, f r * w ^ (l.val*r.val) = f 1 * sine hw l + f 2 * sine hw (l*2) := by
  have h : f 0 = 0 := by
    have h := hf 0
    rw [neg_zero, eq_neg_iff_add_eq_zero, ← two_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  simp_rw [← chi_mul hw]
  rw [show (univ : Finset (ZMod 5)) = {0, 1, -1, 2, -2} by decide, sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  simp only [sine, h, zero_mul, hf, mul_neg, mul_one]
  ring


omit [CharZero K] in
private theorem coeff_mem (hw : IsPrimitiveRoot w 5) (V : ValuationSubring K) (r : ZMod 5) :
    sine hw r ∈ V :=
  V.sub_mem (V.pow_mem (root_mem V (by decide) hw.pow_eq_one) r.val)
    (V.pow_mem (root_mem V (by decide) hw.pow_eq_one) (-r).val)

/-- The two possible choices of the narrower frequency pair use the same
quadratic character, with a change of sign on the diagonal. -/
theorem paley (w u : K) (hw : IsPrimitiveRoot w 5) (hu : IsPrimitiveRoot u 13)
    (F : ZMod 5 → ZMod 13 → K) (hsym : ∀ r j, F (-r) (-j) = F r j)
    (hodd : ∀ r j, F (-r) j = -F r j)
    (ε : ZMod 13) (he : ε = 1 ∨ ε = -1)
    (h1 : ∀ j, F 1 j ≠ 0 ↔ j^6 = ε) (h2 : ∀ j, F 2 j ≠ 0 ↔ j^6 = -ε)
    (l m : ZMod 5) (hl : (l = 1 ∧ m = 2) ∨ (l = 2 ∧ m = 1)) :
    Relation (freq w u F l) (freq w u F m) := by
  let a := sine hw 1
  let b := sine hw 2
  let C := 2 * a * b
  let A := a^2 - b^2
  let B : K := if ε = 1 then -5 else 5
  let X (l : ZMod 5) (j : ZMod 13) := ∑ r, F r j * w ^ (l.val*r.val)
  have ha (V : ValuationSubring K) : A ∈ V :=
    V.sub_mem (V.pow_mem (coeff_mem hw _ _) _) (V.pow_mem (coeff_mem hw _ _) _)
  have hb : B = 5 ∨ B = -5 := by unfold B; split <;> simp
  have hc : C ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (sine_ne hw (by decide)))
    (sine_ne hw (by decide))
  have hx (j) : X 1 j = F 1 j * a + F 2 j * b := by
    unfold X
    rw [two_rows hw _ (fun r => hodd r j), one_mul]
  have hy (j) : X 2 j = F 1 j * b - F 2 j * a := by
    unfold X
    rw [two_rows hw _ (fun r => hodd r j), show (2*2 : ZMod 5) = -1 by decide]
    simp [sine, a, b, sub_eq_add_neg]
    ring
  have H (j) : B * (qrSign j : K) * F 1 j = (-5 : K) * F 1 j ∧
      B * (qrSign j : K) * F 2 j = (5 : K) * F 2 j := by
    have t : ∀ e k : ZMod 13, (e = 1 ∨ e = -1) →
        (k^6 = e → qrSign k = if e = 1 then 1 else -1) ∧
        (k^6 = -e → qrSign k = if e = 1 then -1 else 1) := by decide +kernel
    constructor
    · by_cases h : F 1 j = 0
      · simp [h]
      rw [(t ε j he).1 ((h1 j).mp h)]
      unfold B
      split <;> simp
    · by_cases h : F 2 j = 0
      · simp [h]
      rw [(t ε j he).2 ((h2 j).mp h)]
      unfold B
      split <;> simp
  have hs : a ^ 2 + b ^ 2 = -5 := sine_sq hw
  refine ⟨slice_odd hu F hsym hodd l, slice_odd hu F hsym hodd m, ?_⟩
  rcases hl with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · refine relation_of_identity hu (X 1) (X 2) A B C ha hb hc fun j => ?_
    rw [hx, hy]
    unfold C A
    linear_combination (F 1 j * b + F 2 j * a) * hs - b * (H j).1 + a * (H j).2
  · refine relation_of_identity hu (X 2) (X 1) (-A) B C (fun V => V.neg_mem _ (ha V))
      hb hc fun j => ?_
    rw [hx, hy]
    unfold C A
    linear_combination (F 1 j * a - F 2 j * b) * hs - a * (H j).1 - b * (H j).2

end A36.Cycle65
