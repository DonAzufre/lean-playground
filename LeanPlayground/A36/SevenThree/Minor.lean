module

public import LeanPlayground.A36.SevenThree.Fourier
public import LeanPlayground.A36.Weight
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three Fourier modes on seven points in characteristic three

Every triple of frequencies is an affine image of either `{0,1,2}` or
`{0,1,3}`. The second determinant has an extra factor, the sum of the
three evaluation points. This sum cannot vanish for distinct seventh
roots in characteristic three, since raising to the power 27 inverts
each root.
-/

@[expose] public section

namespace A36.SevenThree

open Finset
open scoped Classical

variable {K : Type*} [Field K] [CharP K 3]

private theorem triple_shape (S : Finset (ZMod 7)) (hS : #S = 3) :
    ∃ (a b : ZMod 7) (m : ℕ), a ≠ b ∧ (m = 2 ∨ m = 3) ∧
      S = {a, b, a + m • (b - a)} := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hS
  have cases : ∀ a b c : ZMod 7, a ≠ b → a ≠ c → b ≠ c →
      c = a + 2 • (b - a) ∨ c = a + 3 • (b - a) ∨
      b = a + 2 • (c - a) ∨ b = a + 3 • (c - a) ∨ b = c + 2 • (a - c) := by decide +kernel
  rcases cases a b c hab hac hbc with h|h|h|h|h
  · exact ⟨a, b, 2, hab, .inl rfl, by rw [← h]⟩
  · exact ⟨a, b, 3, hab, .inr rfl, by rw [← h]⟩
  · exact ⟨a, c, 2, hac, .inl rfl, by rw [← h]; ext; simp [or_comm]⟩
  · exact ⟨a, c, 3, hac, .inr rfl, by rw [← h]; ext; simp [or_comm]⟩
  · exact ⟨c, a, 2, hac.symm, .inl rfl, by rw [← h]; ext; simp; tauto⟩

private theorem sum_ne_zero {x y z : K} (hx : x ^ 7 = 1) (hy : y ^ 7 = 1)
    (hz : z ^ 7 = 1) (hxy : x ≠ y) : x + y + z ≠ 0 := by
  intro h
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h27 := congrArg (fun t : K => t ^ (3 ^ 3 : ℕ)) h
  rw [add_pow_char_pow, add_pow_char_pow, zero_pow (by decide : (3 ^ 3 : ℕ) ≠ 0)] at h27
  have inv (a : K) (ha : a ^ 7 = 1) : a ^ (3 ^ 3 : ℕ) * a = 1 := by
    rw [← pow_succ, show (3 ^ 3 : ℕ) + 1 = 7 * 4 by decide, pow_mul, ha, one_pow]
  have h2 : y * z + x * z + x * y = 0 := by
    linear_combination x*y*z*h27 - y*z*(inv x hx) - x*z*(inv y hy) - x*y*(inv z hz)
  have h3 : (3 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 3
  apply hxy
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n := 2)
  linear_combination (x+y)*h - h2 - x*y*h3

private theorem three_zeros (A B C x y z : K) (m : ℕ) (hm : m = 2 ∨ m = 3)
    (hx : x ^ 7 = 1) (hy : y ^ 7 = 1) (hz : z ^ 7 = 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (a : A + B*x + C*x^m = 0) (b : A + B*y + C*y^m = 0)
    (c : A + B*z + C*z^m = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have h : C * (x-y) * (x-z) * (y-z) = 0 := by
    rcases hm with rfl|rfl
    · linear_combination (y-z)*a + (z-x)*b + (x-y)*c
    · apply (mul_eq_zero.mp (show C * (x-y) * (x-z) * (y-z) * (x+y+z) = 0 from ?_)).resolve_right
        (sum_ne_zero hx hy hz hxy)
      linear_combination (y-z)*a + (z-x)*b + (x-y)*c
  have hC : C = 0 := by
    simpa only [mul_eq_zero, sub_eq_zero, hxy, hxz, hyz, or_false] using h
  have hB : B = 0 := by
    apply (mul_eq_zero.mp (show B * (x-y) = 0 from ?_)).resolve_right (sub_ne_zero.mpr hxy)
    linear_combination a - b - (x^m-y^m)*hC
  exact ⟨by simpa [hB, hC] using a, hB, hC⟩

/-- Three zeros force a vector with at most three Fourier modes to vanish. -/
theorem minor {w : K} (hw : IsPrimitiveRoot w 7) (x : ZMod 7 → K)
    (h : weight (fun l : ZMod 7 => ∑ r, x r * w ^ (l.val * r.val)) ≤ 3) :
    (∀ j, x j = 0) ∨ 5 ≤ weight x := by
  by_cases hx : 5 ≤ weight x
  · exact .inr hx
  left
  have hz : 3 ≤ #{i | x i = 0} := by
    have he := card_filter_add_card_filter_not (s := univ) (fun i => x i = 0)
    rw [card_univ, ZMod.card] at he
    change #{i | x i = 0} + weight x = 7 at he
    omega
  obtain ⟨U, hU, hu⟩ := exists_subset_card_eq hz
  obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := card_eq_three.mp hu
  let F := fun l : ZMod 7 => ∑ r, x r * w ^ (l.val * r.val)
  obtain ⟨S, hS, _, hcard⟩ := exists_subsuperset_card_eq
    (filter_subset (fun l => F l ≠ 0) univ) h (by rw [card_univ, ZMod.card]; decide)
  obtain ⟨a, b, m, hab, hm, rfl⟩ := triple_shape S hcard
  let c := a + m • (b - a)
  change #{a,b,c} = 3 at hcard
  have hac : a ≠ c := by
    intro he
    simp [← he, hab.symm] at hcard
  have hbc : b ≠ c := by
    intro he
    simp [← he, hab] at hcard
  let u := fun r : ZMod 7 => chi hw ((b - a) * -r)
  have hinj : Function.Injective u := (chi_mul_inj hw _ (sub_ne_zero.mpr hab.symm)).comp
    neg_injective
  have hroot (r) : u r ^ 7 = 1 := by
    rw [show u r = chi hw ((b - a) * -r) from rfl, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
      show (↑(7 : ℕ) : ZMod 7) = 0 from ZMod.natCast_self 7, zero_mul, AddChar.map_zero_eq_one]
  have hrepr (r : ZMod 7) :
      (F a + F b * u r + F c * u r ^ m) * chi hw (a * -r) = x r * 7 := by
    rw [← inv7 hw x r]
    change _ = ∑ l, F l * w ^ (l.val * (-r).val)
    rw [← sum_subset (subset_univ ({a,b,c} : Finset (ZMod 7))) (f := fun l =>
      F l * w ^ (l.val * (-r).val)) ?_, sum_insert (by simp [hab, hac]), sum_pair hbc]
    · have hb : u r * chi hw (a * -r) = chi hw (b * -r) := by
        unfold u
        rw [← AddChar.map_add_eq_mul, ← add_mul, sub_add_cancel]
      have hc : u r ^ m * chi hw (a * -r) = chi hw (c * -r) := by
        unfold u c
        rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, ← smul_mul_assoc,
          ← add_mul, add_comm (m • _)]
      rw [add_mul, add_mul, mul_assoc (F c), mul_assoc (F b), hb, hc,
        chi_mul, chi_mul, chi_mul, add_assoc]
    intro l _ hl
    have h0 : F l = 0 := by_contra fun hn => hl (hS (mem_filter.mpr ⟨mem_univ _, hn⟩))
    rw [h0, zero_mul]
  have hvan (r : ZMod 7) (hr : r ∈ ({i,j,k} : Finset (ZMod 7))) :
      F a + F b * u r + F c * u r ^ m = 0 := by
    have e := hrepr r
    rw [(mem_filter.mp (hU hr)).2, zero_mul, chi_mul] at e
    exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero _ (hw.ne_zero (by decide)))
  obtain ⟨ha, hb, hc⟩ := three_zeros (F a) (F b) (F c) (u i) (u j) (u k) m hm
    (hroot _) (hroot _) (hroot _) (hinj.ne hij) (hinj.ne hik) (hinj.ne hjk)
    (hvan i (by simp)) (hvan j (by simp)) (hvan k (by simp))
  have h7 : (7 : K) ≠ 0 := by
    exact_mod_cast (mt (CharP.cast_eq_zero_iff K 3 7).mp (by decide : ¬ 3 ∣ 7))
  intro r
  apply mul_right_cancel₀ h7
  simp [← hrepr, ha, hb, hc]

end A36.SevenThree
