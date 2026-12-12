module

public import LeanPlayground.A36.FiveThree.Single
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Two independent coefficients in characteristic thirteen

Frobenius permutes the two odd character differences up to sign.
Their squared sum is minus five, so no nonzero combination over the
prime field vanishes. The even character sums yield a second basis.
-/

@[expose] public section

namespace A36.Cycle65

open FiveThree Finset

variable {K : Type*} [Field K] {w : K}

noncomputable def sine (hw : IsPrimitiveRoot w 5) (r : ZMod 5) : K :=
  chi hw r - chi hw (-r)

noncomputable def cosine (hw : IsPrimitiveRoot w 5) (r : ZMod 5) : K :=
  chi hw r + chi hw (-r)

theorem sine_ne (hw : IsPrimitiveRoot w 5) {r : ZMod 5} (hr : r ≠ 0) :
    sine hw r ≠ 0 := by
  have hinj : Function.Injective (chi hw) :=
    fun i j h => ZMod.val_injective 5 (hw.pow_inj i.val_lt j.val_lt h)
  exact sub_ne_zero.mpr fun h => hr
    ((by decide : ∀ i : ZMod 5, i = -i → i = 0) r (hinj h))

theorem sine_sq (hw : IsPrimitiveRoot w 5) :
    sine hw 1 ^ 2 + sine hw 2 ^ 2 = -5 := by
  have aux (i : ZMod 5) :
      sine hw i ^ 2 = chi hw (i+i) + chi hw (-i + -i) - 2 := by
    have h : chi hw i * chi hw (-i) = 1 := by rw [← AddChar.map_add_eq_mul]; simp
    rw [sine, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    linear_combination -2 * h
  have h := ortho hw (1 : ZMod 5)
  rw [ite_eq_right (by decide), show (univ : Finset (ZMod 5)) = {0,1,-1,2,-2} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton] at h
  simp only [mul_one, AddChar.map_zero_eq_one] at h
  rw [aux, aux, show (1+1 : ZMod 5) = 2 by decide,
    show (-1 + -1 : ZMod 5) = -2 by decide, show (2+2 : ZMod 5) = -1 by decide,
    show (-2 + -2 : ZMod 5) = 1 by decide]
  linear_combination h

private theorem mixed_one (hw : IsPrimitiveRoot w 5) :
    cosine hw 2 * sine hw 1 = -sine hw 1 - sine hw 2 := by
  simp only [sine, cosine, add_mul, mul_sub, ← AddChar.map_add_eq_mul]
  rw [show (2 + 1 : ZMod 5) = -2 by decide, show (2 + -1 : ZMod 5) = 1 by decide,
    show (-2 + 1 : ZMod 5) = -1 by decide, show (-2 + -1 : ZMod 5) = 2 by decide]
  ring

private theorem mixed_two (hw : IsPrimitiveRoot w 5) :
    cosine hw 1 * sine hw 2 = sine hw 1 - sine hw 2 := by
  simp only [sine, cosine, add_mul, mul_sub, ← AddChar.map_add_eq_mul]
  rw [show (1 + 2 : ZMod 5) = -2 by decide, show (1 + -2 : ZMod 5) = -1 by decide,
    show (-1 + 2 : ZMod 5) = 1 by decide, show (-1 + -2 : ZMod 5) = 2 by decide]
  ring

variable [CharP K 13]

theorem two_ne : (2 : K) ≠ 0 := by
  exact_mod_cast (mt (CharP.cast_eq_zero_iff K 13 2).mp (by decide : ¬ 13 ∣ 2))

theorem five_ne : (5 : K) ≠ 0 := by
  exact_mod_cast (mt (CharP.cast_eq_zero_iff K 13 5).mp (by decide : ¬ 13 ∣ 5))

local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

private theorem independence (hw : IsPrimitiveRoot w 5) (x y : K)
    (hx : frobenius K 13 x = x) (hy : frobenius K 13 y = y)
    (h : sine hw 1 * x + sine hw 2 * y = 0) : x = 0 ∧ y = 0 := by
  have hf (r : ZMod 5) : frobenius K 13 (chi hw r) = chi hw (13 * r) := by
    rw [frobenius_def, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_ofNat]
  have h1 : frobenius K 13 (sine hw 1) = -sine hw 2 := by
    rw [sine, map_sub, hf, hf, show (13 * 1 : ZMod 5) = -2 by decide,
      show (13 * -1 : ZMod 5) = 2 by decide, sine, neg_sub]
  have h2 : frobenius K 13 (sine hw 2) = sine hw 1 := by
    rw [sine, map_sub, hf, hf, show (13 * 2 : ZMod 5) = 1 by decide,
      show (13 * -2 : ZMod 5) = -1 by decide, sine]
  have h' := congrArg (frobenius K 13) h
  rw [map_add, map_mul, map_mul, map_zero, h1, h2, hx, hy] at h'
  constructor
  · apply (mul_eq_zero.mp (show (5 : K) * x = 0 from ?_)).resolve_left five_ne
    linear_combination x * sine_sq hw - sine hw 1 * h + sine hw 2 * h'
  · apply (mul_eq_zero.mp (show (5 : K) * y = 0 from ?_)).resolve_left five_ne
    linear_combination y * sine_sq hw - sine hw 2 * h - sine hw 1 * h'

private theorem mixed_independence (hw : IsPrimitiveRoot w 5) (x y : K)
    (hx : frobenius K 13 x = x) (hy : frobenius K 13 y = y)
    (h : (cosine hw 2 * sine hw 1) * x + (cosine hw 1 * sine hw 2) * y = 0) :
    x = 0 ∧ y = 0 := by
  rw [mixed_one, mixed_two] at h
  obtain ⟨h₁, h₂⟩ := independence hw (-x + y) (-x - y)
    (by rw [map_add, map_neg, hx, hy]) (by rw [map_sub, map_neg, hx, hy])
    (by linear_combination h)
  have hxx : x = 0 := by
    apply (mul_eq_zero.mp (show (2 : K) * x = 0 from ?_)).resolve_left two_ne
    linear_combination -h₁ - h₂
  exact ⟨hxx, by simpa [hxx] using h₁⟩

theorem separate_even (hw : IsPrimitiveRoot w 5) (d : K) (x y : ZMod 13)
    (u v : K) (hu : u = d * sine hw 1 * (x.val : K))
    (hv : v = d * sine hw 2 * (y.val : K))
    (h : u + v = 0 ∨ cosine hw 2 * u + cosine hw 1 * v = 0) :
    u = 0 ∧ v = 0 := by
  subst u v
  by_cases hd : d = 0
  · simp [hd]
  have H : (x.val : K) = 0 ∧ (y.val : K) = 0 := by
    rcases h with h|h
    · apply independence hw _ _ (map_natCast _ _) (map_natCast _ _)
      exact (mul_eq_zero.mp (show d * _ = 0 from by linear_combination h)).resolve_left hd
    · apply mixed_independence hw _ _ (map_natCast _ _) (map_natCast _ _)
      exact (mul_eq_zero.mp (show d * _ = 0 from by linear_combination h)).resolve_left hd
  simp [H]

theorem separate_odd (hw : IsPrimitiveRoot w 5) (d : K) (x y : ZMod 13)
    (u v : K)
    (huv : (u = d * (x.val : K) ∧ v = d * (y.val : K)) ∨
      (u = d * cosine hw 1 * (x.val : K) ∧ v = d * cosine hw 2 * (y.val : K)))
    (h : sine hw 2 * u - sine hw 1 * v = 0) : u = 0 ∧ v = 0 := by
  by_cases hd : d = 0
  · rcases huv with h|h <;> simp_all
  rcases huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have H := independence hw (-(y.val : K)) (x.val : K)
      (by rw [map_neg, map_natCast]) (map_natCast _ _) (by
        apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
        linear_combination h)
    simp [neg_eq_zero.mp H.1, H.2]
  · have H := mixed_independence hw (-(y.val : K)) (x.val : K)
      (by rw [map_neg, map_natCast]) (map_natCast _ _) (by
        apply (mul_eq_zero.mp (show d * _ = 0 from ?_)).resolve_left hd
        linear_combination h)
    simp [neg_eq_zero.mp H.1, H.2]

end A36.Cycle65
