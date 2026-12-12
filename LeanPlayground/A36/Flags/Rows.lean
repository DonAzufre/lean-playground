module

public import LeanPlayground.A36.ThreePrime.Fourier
import LeanPlayground.A36.Flags.Prime
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Three spatial rows and frequency triples

An order `3m` admits coordinates by residues modulo three in space and
residues modulo `m` in frequency. These coordinates are bijections even
when three divides `m`.
-/

@[expose] public noncomputable section

namespace A36.Flags

open Finset ThreePrime

variable {m : ℕ} [NeZero m] [NeZero (m*3)]

def pos (i : ZMod 3) (x : ZMod m) : ZMod (m*3) :=
  3 * (x.val : ZMod (m*3)) + (i.val : ZMod (m*3))

def freq (j : ZMod m) (k : ZMod 3) : ZMod (m*3) :=
  (j.val : ZMod (m*3)) + (m : ZMod (m*3)) * (k.val : ZMod (m*3))

def row (S : Finset (ZMod (m*3))) (i : ZMod 3) : Finset (ZMod m) :=
  univ.filter fun x => pos i x ∈ S

def tile (T : Finset (ZMod (m*3))) (j : ZMod m) : ℕ :=
  #{k : ZMod 3 | freq j k ∈ T}

def tiles (T : Finset (ZMod (m*3))) (r : ℕ) : Finset (ZMod m) :=
  univ.filter fun j => r ≤ tile T j

/-- Spatial coordinates, with residue modulo three first. -/
def posEquiv : ZMod 3 × ZMod m ≃ ZMod (m*3) := by
  refine Equiv.ofBijective (fun z => pos z.1 z.2)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, by simp [Nat.mul_comm]⟩)
  intro y
  have h : y.val / 3 < m := (Nat.div_lt_iff_lt_mul (by decide)).mpr y.val_lt
  refine ⟨(y.val, (y.val / 3 : ℕ)), ?_⟩
  simp only [pos, ZMod.val_natCast_of_lt h, ZMod.val_natCast]
  rw [← Nat.cast_ofNat (R := ZMod (m*3)) (n := 3), ← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod,
    ZMod.natCast_zmod_val]

/-- Frequency coordinates, grouping the three lifts of each residue modulo `m`. -/
def freqEquiv : ZMod m × ZMod 3 ≃ ZMod (m*3) := by
  refine Equiv.ofBijective (fun z => freq z.1 z.2)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, by simp⟩)
  intro y
  have h : y.val / m < 3 := (Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr
    (y.val_lt.trans_eq (Nat.mul_comm m 3))
  refine ⟨(y.val, (y.val / m : ℕ)), ?_⟩
  simp only [freq, ZMod.val_natCast_of_lt h, ZMod.val_natCast]
  rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]

@[simp] theorem posEquiv_apply (i : ZMod 3) (x : ZMod m) : posEquiv (i,x) = pos i x := rfl

@[simp] theorem freqEquiv_apply (j : ZMod m) (k : ZMod 3) : freqEquiv (j,k) = freq j k := rfl

omit [NeZero m] [NeZero (m*3)] in
private theorem triple_vanish (r : ℕ) (h : (r : ZMod m) = 0) :
    (3 : ZMod (m*3)) * r = 0 := by
  rw [← Nat.cast_ofNat (R := ZMod (m*3)) (n := 3), ← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
    Nat.mul_comm 3]
  exact Nat.mul_dvd_mul ((ZMod.natCast_eq_zero_iff _ _).mp h) (dvd_refl _)

omit [NeZero (m*3)] in
theorem neg_pos_zero (x : ZMod m) : -pos 0 x = pos 0 (-x) := by
  have h := triple_vanish (m := m) (x.val + (-x).val)
    (by rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel])
  rw [Nat.cast_add, mul_add] at h
  simpa only [pos, ZMod.val_zero, Nat.cast_zero, add_zero] using neg_eq_of_add_eq_zero_right h

omit [NeZero (m*3)] in
theorem pos_zero_neg (x : ZMod m) : pos 0 (-x) = -pos 0 x := (neg_pos_zero _).symm

omit [NeZero (m*3)] in
theorem neg_pos_one (x : ZMod m) : -pos 1 x = pos 2 (-x - 1) := by
  have h := triple_vanish (m := m) (x.val + (-x - 1).val + 1)
    (by rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      Nat.cast_one, add_assoc, sub_add_cancel, add_neg_cancel])
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at h
  simp only [pos, show (1 : ZMod 3).val = 1 by decide,
    show (2 : ZMod 3).val = 2 by decide, Nat.cast_one, Nat.cast_ofNat]
  linear_combination -h

omit [NeZero (m*3)] in
private theorem character_scale {n a : ℕ} [NeZero n] (hn : n = a * m) (y : ℕ) :
    character ((a*y : ℕ) : ZMod n) = character (y : ZMod m) := by
  have ha : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (left_ne_zero_of_mul
    (show a*m ≠ 0 by rw [← hn]; exact NeZero.ne n))
  have he : (n : ℂ) = (a : ℂ) * m := by exact_mod_cast hn
  rw [character_natCast, character_natCast, he, Nat.cast_mul, mul_left_comm _ (a : ℂ),
    mul_div_mul_left _ _ ha]

private theorem row_kernel (j : ZMod m) (k i : ZMod 3) (x : ZMod m) :
    character (freq j k * pos i x) =
      character ((j.val : ZMod (m*3)) * (i.val : ZMod (m*3))) *
        character (j*x) * character (k*i) := by
  have hx := character_scale (Nat.mul_comm m 3) (j.val * x.val)
  have hi := character_scale (rfl : m*3 = m*3) (k.val * i.val)
  rw [Nat.cast_mul (α := ZMod m), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hx
  rw [Nat.cast_mul (α := ZMod 3), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hi
  rw [← hx, ← hi, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  have hz : (m : ZMod (m*3)) * 3 = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (m*3)
  unfold freq pos
  push_cast
  linear_combination (k.val : ZMod (m*3)) * (x.val : ZMod (m*3)) * hz

/-- For each fixed frequency modulo `m`, the three row coefficients
acquire nonzero phase factors before the final length-three transform. -/
def rowMode (f : ZMod (m*3) → ℂ) (j : ZMod m) (i : ZMod 3) : ℂ :=
  character ((j.val : ZMod (m*3)) * (i.val : ZMod (m*3))) *
    transform (fun x => f (pos i x)) j

theorem row_transform (f : ZMod (m*3) → ℂ) (j : ZMod m) (k : ZMod 3) :
    transform f (freq j k) = transform (rowMode f j) k := by
  rw [transform, ← Equiv.sum_comp posEquiv, Fintype.sum_prod_type, transform]
  refine sum_congr rfl fun i _ => ?_
  rw [rowMode, transform, mul_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [posEquiv_apply, row_kernel]
  ring

variable {T : Finset (ZMod (m*3))} {f : ZMod (m*3) → ℂ}

private theorem row_support (ht : ∀ l, transform f l ≠ 0 → l ∈ T)
    (j : ZMod m) (i : ZMod 3) (hi : transform (fun x => f (pos i x)) j ≠ 0) :
    3 < weight (rowMode f j) + tile T j := by
  have hne : rowMode f j ≠ 0 := by
    intro h
    exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [AddChar.norm_apply]; exact one_ne_zero))
      hi (congrFun h i)
  refine (prime_uncertainty (by decide) (rowMode f j) hne).trans_le
    (Nat.add_le_add_left ?_ _)
  refine card_le_card fun k hk => mem_filter.mpr ⟨mem_univ k, ht _ ?_⟩
  rw [row_transform]
  exact (mem_filter.mp hk).2

/-- A nonzero coefficient on any row needs at least one member of its
frequency triple. -/
theorem row_nonempty (i : ZMod 3) (ht : ∀ l, transform f l ≠ 0 → l ∈ T) (j : ZMod m) :
    transform (fun x => f (pos i x)) j ≠ 0 → j ∈ tiles T 1 := by
  intro hj
  have h := row_support ht j i hj
  have hb : weight (rowMode f j) ≤ 3 := (card_le_univ _).trans_eq (ZMod.card 3)
  exact mem_filter.mpr ⟨mem_univ j, by omega⟩

/-- Once the central row is zero, a nonzero coefficient on row one
requires at least two frequencies in the same triple. -/
theorem row_one (ht : ∀ l, transform f l ≠ 0 → l ∈ T)
    (h0 : ∀ x, f (pos 0 x) = 0) (j : ZMod m) :
    transform (fun x => f (pos 1 x)) j ≠ 0 → j ∈ tiles T 2 := by
  intro hj
  have h := row_support ht j 1 hj
  have hz : rowMode f j 0 = 0 := by simp [rowMode, transform, h0]
  have hb : weight (rowMode f j) ≤ 2 := by
    refine le_trans (card_le_card (t := univ.erase (0 : ZMod 3)) ?_) (by simp [ZMod.card])
    intro k hk
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    exact fun e => (mem_filter.mp hk).2 (e ▸ hz)
  exact mem_filter.mpr ⟨mem_univ j, by omega⟩

omit [NeZero (m*3)] in
private theorem noncentral_zero (he : ∀ j, f (-j) = f j)
    (h1 : ∀ x, f (pos 1 x) = 0) (i : ZMod 3) (hi : i ≠ 0) (x : ZMod m) :
    f (pos i x) = 0 := by
  have h : i = 1 ∨ i = 2 :=
    (by decide : ∀ i : ZMod 3, i ≠ 0 → i = 1 ∨ i = 2) i hi
  rcases h with rfl | rfl
  · exact h1 x
  · have hx : -(-x-1)-1 = x := by ring
    rw [← hx, ← neg_pos_one, he, h1]

/-- If an even vector vanishes on row one, every nonzero coefficient
on row zero requires its entire frequency triple. -/
theorem row_full (ht : ∀ l, transform f l ≠ 0 → l ∈ T) (he : ∀ j, f (-j) = f j)
    (h1 : ∀ x, f (pos 1 x) = 0) (j : ZMod m) :
    transform (fun x => f (pos 0 x)) j ≠ 0 → j ∈ tiles T 3 := by
  intro hj
  have h := row_support ht j 0 hj
  have hb : weight (rowMode f j) ≤ 1 := by
    refine le_trans (card_le_card (t := {(0 : ZMod 3)}) ?_) (card_singleton _).le
    intro i hi
    refine mem_singleton.mpr (by_contra fun hn => (mem_filter.mp hi).2 ?_)
    simp [rowMode, transform, noncentral_zero he h1 i hn]
  exact mem_filter.mpr ⟨mem_univ j, by omega⟩

/-- An even vector is determined by its rows zero and one. -/
theorem rows_ext (he : ∀ j, f (-j) = f j)
    (h0 : ∀ x, f (pos 0 x) = 0) (h1 : ∀ x, f (pos 1 x) = 0) : f = 0 := by
  funext z
  obtain ⟨⟨i, x⟩, rfl⟩ := posEquiv.surjective z
  change f (pos i x) = 0
  by_cases hi : i = 0
  · exact hi ▸ h0 x
  · exact noncentral_zero he h1 i hi x

end A36.Flags
