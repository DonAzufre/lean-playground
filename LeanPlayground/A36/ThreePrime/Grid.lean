module

public import LeanPlayground.A36.Spectrum
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Rectangular coordinates for a cycle of length `3p`

The coordinates are scaled by the complementary factors. Thus the Fourier
kernel separates into characters of orders `3` and `p` without inverse factors.
-/

@[expose] public section

namespace A36.ThreePrime

private theorem primitive_stride {n a b : ℕ} [NeZero n] [NeZero b]
    (hn : n = a * b) (h : Nat.Coprime a b) :
    IsPrimitiveRoot (character (↑(b * b : ℕ) : ZMod n)) a := by
  have hpow (k : ℕ) : character (↑(b * b : ℕ) : ZMod n) ^ k = 1 ↔ a ∣ k := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← Nat.cast_mul, character_eq_one_iff,
      ZMod.natCast_eq_zero_iff, hn, ← Nat.mul_assoc, Nat.mul_dvd_mul_iff_right (NeZero.pos b),
      h.dvd_mul_right]
  exact ⟨(hpow a).mpr (dvd_refl a), fun k => (hpow k).mp⟩

variable {p : ℕ} [NeZero p]

/-- The index of the pair `(r,s)` is `p*r + 3*s` modulo `3*p`. -/
noncomputable def grid (hp : Nat.Coprime 3 p) : ZMod 3 × ZMod p ≃ ZMod (3 * p) :=
  Equiv.ofBijective (fun i => ↑(p * i.1.val + 3 * i.2.val : ℕ)) (by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp [ZMod.card]⟩
    intro i j he
    apply Prod.ext
    · apply ((ZMod.isUnit_iff_coprime p 3).mpr hp.symm).mul_left_cancel
      have h := congrArg (ZMod.castHom (dvd_mul_right 3 p) (ZMod 3)) he
      simpa only [map_add, map_mul, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
        ZMod.natCast_self, zero_mul, add_zero] using h
    · apply ((ZMod.isUnit_iff_coprime 3 p).mpr hp).mul_left_cancel
      have h := congrArg (ZMod.castHom (dvd_mul_left p 3) (ZMod p)) he
      simpa only [map_add, map_mul, map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
        ZMod.natCast_self, zero_mul, zero_add] using h)

theorem grid_apply (hp : Nat.Coprime 3 p) (i : ZMod 3 × ZMod p) :
    grid hp i = ↑(p * i.1.val + 3 * i.2.val : ℕ) := rfl

/-- The Fourier matrix on the grid is a tensor product of two prime-length kernels
when `p` is prime. The factorization itself only uses coprimality. -/
theorem grid_character (hp : Nat.Coprime 3 p) :
    ∃ u v : ℂ, IsPrimitiveRoot u 3 ∧ IsPrimitiveRoot v p ∧
      ∀ i j : ZMod 3 × ZMod p, character (grid hp i * grid hp j) =
        u ^ (i.1.val * j.1.val) * v ^ (i.2.val * j.2.val) := by
  refine ⟨_, _, primitive_stride (n := 3 * p) rfl hp,
    primitive_stride (n := 3 * p) (Nat.mul_comm 3 p) hp.symm, fun i j => ?_⟩
  rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul,
    nsmul_eq_mul, nsmul_eq_mul, grid_apply, grid_apply]
  congr 1
  have hn : (3 : ZMod (3 * p)) * p = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (3 * p)
  push_cast
  linear_combination
    ((i.1.val : ZMod (3 * p)) * j.2.val + (i.2.val : ZMod (3 * p)) * j.1.val) * hn

private theorem stride_neg {m n k : ℕ} [NeZero n] (h : m * n = k) (r : ZMod n) :
    (m : ZMod k) * ((-r).val : ZMod k) = -((m : ZMod k) * r.val) := by
  by_cases hr : r = 0
  · simp [hr]
  let : NeZero r := ⟨hr⟩
  have hm : (m : ZMod k) * n = 0 := by rw [← Nat.cast_mul, h, ZMod.natCast_self]
  rw [ZMod.val_neg_of_ne_zero, Nat.cast_sub r.val_lt.le, mul_sub, hm, zero_sub]

theorem grid_neg (hp : Nat.Coprime 3 p) (i : ZMod 3 × ZMod p) :
    grid hp (-i) = -grid hp i := by
  simp only [grid_apply, Prod.fst_neg, Prod.snd_neg, Nat.cast_add, Nat.cast_mul,
    stride_neg (Nat.mul_comm p 3), stride_neg (rfl : 3 * p = 3 * p), neg_add]

private theorem prod_stride {m n k : ℕ} [NeZero n] [NeZero k] (h : m * n = k)
    (hn : 1 < n) (t : ℝ) (a : ZMod k) :
    ∏ j : ZMod n, phase t (a + (m : ZMod k) * (j.val : ZMod k)) = 1 := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun he => by
    rw [he, zero_mul] at h
    exact NeZero.ne k h.symm
  have hb : (m : ZMod k) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    apply Nat.not_dvd_of_pos_of_lt hm
    rw [← h]
    simpa using Nat.mul_lt_mul_of_pos_left hn hm
  have hp : (n : ZMod k) * m = 0 := by
    rw [mul_comm, ← Nat.cast_mul, h, ZMod.natCast_self]
  rw [← phase_prod t a m n hb hp]
  refine Finset.prod_bij (fun (j : ZMod n) _ => j.val) (fun j _ => Finset.mem_range.mpr j.val_lt)
    (fun _ _ _ _ h => ZMod.val_injective _ h) ?_ (fun j _ => ?_)
  · exact fun i hi => ⟨↑i, Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)⟩
  · rw [mul_comm (m : ZMod k)]

/-- Multiplying all phases in a fixed row gives one. -/
theorem grid_prod_row (hp : Nat.Coprime 3 p) (hp1 : 1 < p) (t : ℝ) (r : ZMod 3) :
    ∏ j : ZMod p, phase t (grid hp (r, j)) = 1 := by
  simp only [grid_apply, Nat.cast_add, Nat.cast_mul]
  exact prod_stride (rfl : 3 * p = 3 * p) hp1 t _

/-- Multiplying all phases in a fixed column gives one. -/
theorem grid_prod_col (hp : Nat.Coprime 3 p) (t : ℝ) (j : ZMod p) :
    ∏ r : ZMod 3, phase t (grid hp (r, j)) = 1 := by
  simp only [grid_apply, Nat.cast_add, Nat.cast_mul, add_comm ((p : ZMod (3 * p)) * _)]
  exact prod_stride (Nat.mul_comm p 3) (by decide) t _

/-- A row of length `d*p` splits into `d` blocks, each with phase product one. -/
theorem grid_prod_block {d p : ℕ} [NeZero (d * p)] [NeZero p]
    (hp : Nat.Coprime 3 (d * p)) (hp1 : 1 < p) (t : ℝ) (r : ZMod 3) (s : ℕ) (hs : s < d) :
    ∏ j : ZMod p, phase t (grid hp (r, ↑(s + d * j.val : ℕ))) = 1 := by
  let a : ZMod (3 * (d * p)) := ↑(d * p * r.val + 3 * s : ℕ)
  rw [← prod_stride (Nat.mul_assoc 3 d p) hp1 t a]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h : s + d * j.val < d * p := calc
    _ < d + d * j.val := Nat.add_lt_add_right hs _
    _ = d * (j.val + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ j.val_lt
  rw [grid_apply]
  congr 1
  simp only [a, ZMod.val_natCast_of_lt h]
  push_cast
  ring

end A36.ThreePrime
