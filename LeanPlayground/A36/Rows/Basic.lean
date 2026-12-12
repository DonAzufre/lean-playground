module

public import LeanPlayground.A36.ThreePrime.Fourier
import LeanPlayground.A36.Flags.Prime
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Spatial rows and frequency tiles

Decompose the cycle of length `m*p` by residues modulo `p` in space
and modulo `m` in frequency, without coprimality assumptions.
When `p` is prime, the vanishing of `r` rows forces the row transforms
to be supported on tiles containing at least `r+1` frequencies.
-/

@[expose] public noncomputable section

namespace A36.Rows

open Finset ThreePrime

variable {m p : ℕ} [NeZero m] [NeZero p] [NeZero (m*p)]

def pos (i : ZMod p) (x : ZMod m) : ZMod (m*p) :=
  (p : ZMod (m*p)) * (x.val : ZMod (m*p)) + (i.val : ZMod (m*p))

def freq (j : ZMod m) (k : ZMod p) : ZMod (m*p) :=
  (j.val : ZMod (m*p)) + (m : ZMod (m*p)) * (k.val : ZMod (m*p))

def row (S : Finset (ZMod (m*p))) (i : ZMod p) : Finset (ZMod m) :=
  univ.filter fun x => pos i x ∈ S

def tile (T : Finset (ZMod (m*p))) (j : ZMod m) : ℕ :=
  #{k : ZMod p | freq j k ∈ T}

def tiles (T : Finset (ZMod (m*p))) (r : ℕ) : Finset (ZMod m) :=
  univ.filter fun j => r ≤ tile T j

/-- Spatial coordinates, with residue modulo `p` first. -/
def posEquiv : ZMod p × ZMod m ≃ ZMod (m*p) := by
  refine Equiv.ofBijective (fun z => pos z.1 z.2)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, by simp [Nat.mul_comm]⟩)
  intro y
  have h : y.val / p < m := (Nat.div_lt_iff_lt_mul (NeZero.pos p)).mpr y.val_lt
  refine ⟨(y.val, (y.val / p : ℕ)), ?_⟩
  simp only [pos, ZMod.val_natCast_of_lt h, ZMod.val_natCast]
  rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod,
    ZMod.natCast_zmod_val]

/-- Frequency coordinates, grouping the `p` lifts of each residue modulo `m`. -/
def freqEquiv : ZMod m × ZMod p ≃ ZMod (m*p) := by
  refine Equiv.ofBijective (fun z => freq z.1 z.2)
    ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, by simp⟩)
  intro y
  have h : y.val / m < p := (Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr
    (y.val_lt.trans_eq (Nat.mul_comm m p))
  refine ⟨(y.val, (y.val / m : ℕ)), ?_⟩
  simp only [freq, ZMod.val_natCast_of_lt h, ZMod.val_natCast]
  rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]

@[simp] theorem posEquiv_apply (i : ZMod p) (x : ZMod m) : posEquiv (i,x) = pos i x := rfl

@[simp] theorem freqEquiv_apply (j : ZMod m) (k : ZMod p) : freqEquiv (j,k) = freq j k := rfl

omit [NeZero m] [NeZero p] [NeZero (m*p)] in
private theorem scaled_vanish (p r : ℕ) (h : (r : ZMod m) = 0) :
    (p : ZMod (m*p)) * r = 0 := by
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff,
    Nat.mul_comm p]
  exact Nat.mul_dvd_mul ((ZMod.natCast_eq_zero_iff _ _).mp h) (dvd_refl _)

omit [NeZero p] [NeZero (m*p)] in
theorem neg_pos_zero (x : ZMod m) : -pos (0 : ZMod p) x = pos 0 (-x) := by
  have h := scaled_vanish (m := m) p (x.val + (-x).val)
    (by rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_neg_cancel])
  rw [Nat.cast_add, mul_add] at h
  simpa only [pos, ZMod.val_zero, Nat.cast_zero, add_zero] using neg_eq_of_add_eq_zero_right h

omit [NeZero p] [NeZero (m*p)] in
theorem pos_zero_neg (x : ZMod m) : pos (0 : ZMod p) (-x) = -pos 0 x := (neg_pos_zero _).symm

omit [NeZero (m*p)] in
theorem neg_pos (i : ZMod p) (x : ZMod m) :
    -pos i x = pos (-i) (if i = 0 then -x else -x - 1) := by
  by_cases hi : i = 0
  · simpa only [hi, neg_zero, ite_true] using (neg_pos_zero (p := p) x)
  have h := scaled_vanish (m := m) p (x.val + (-x - 1).val + 1)
    (by rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      Nat.cast_one, add_assoc, sub_add_cancel, add_neg_cancel])
  have hn : i.val + (-i).val = p := by
    let : NeZero i := ⟨hi⟩
    rw [ZMod.val_neg_of_ne_zero, Nat.add_sub_of_le i.val_lt.le]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at h
  rw [ite_eq_right hi, pos, pos]
  have hc := congrArg (Nat.cast (R := ZMod (m*p))) hn
  rw [Nat.cast_add] at hc
  linear_combination -h - hc

omit [NeZero (m*p)] in
private theorem character_scale {n a : ℕ} [NeZero n] (hn : n = a * m) (y : ℕ) :
    character ((a*y : ℕ) : ZMod n) = character (y : ZMod m) := by
  have ha : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (left_ne_zero_of_mul
    (show a*m ≠ 0 by rw [← hn]; exact NeZero.ne n))
  have he : (n : ℂ) = (a : ℂ) * m := by exact_mod_cast hn
  rw [character_natCast, character_natCast, he, Nat.cast_mul, mul_left_comm _ (a : ℂ),
    mul_div_mul_left _ _ ha]

private theorem row_kernel (j : ZMod m) (k i : ZMod p) (x : ZMod m) :
    character (freq j k * pos i x) =
      character ((j.val : ZMod (m*p)) * (i.val : ZMod (m*p))) *
        character (j*x) * character (k*i) := by
  have hx := character_scale (Nat.mul_comm m p) (j.val * x.val)
  have hi := character_scale (rfl : m*p = m*p) (k.val * i.val)
  rw [Nat.cast_mul (α := ZMod m), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hx
  rw [Nat.cast_mul (α := ZMod p), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hi
  rw [← hx, ← hi, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  have hz : (m : ZMod (m*p)) * p = 0 := by
    simpa only [Nat.cast_mul] using ZMod.natCast_self (m*p)
  unfold freq pos
  push_cast
  linear_combination (k.val : ZMod (m*p)) * (x.val : ZMod (m*p)) * hz

/-- For each fixed frequency modulo `m`, the `p` row coefficients
acquire nonzero phase factors before the final length-`p` transform. -/
def rowMode (f : ZMod (m*p) → ℂ) (j : ZMod m) (i : ZMod p) : ℂ :=
  character ((j.val : ZMod (m*p)) * (i.val : ZMod (m*p))) *
    transform (fun x => f (pos i x)) j

theorem row_transform (f : ZMod (m*p) → ℂ) (j : ZMod m) (k : ZMod p) :
    transform f (freq j k) = transform (rowMode f j) k := by
  rw [transform, ← Equiv.sum_comp posEquiv, Fintype.sum_prod_type, transform]
  refine sum_congr rfl fun i _ => ?_
  rw [rowMode, transform, mul_sum, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [posEquiv_apply, row_kernel]
  ring

variable {T : Finset (ZMod (m*p))} {f : ZMod (m*p) → ℂ}

/-- Vanishing rows constrain the frequency support of each spatial row. -/
theorem row_support (hp : p.Prime) (ht : ∀ l, transform f l ≠ 0 → l ∈ T)
    (I : Finset (ZMod p)) (hI : ∀ i ∈ I, ∀ x, f (pos i x) = 0) (i : ZMod p) (j : ZMod m) :
    transform (fun x => f (pos i x)) j ≠ 0 → j ∈ tiles T (#I + 1) := by
  intro hi
  have hne : rowMode f j ≠ 0 := by
    intro h
    exact mul_ne_zero (norm_ne_zero_iff.mp (by rw [AddChar.norm_apply]; exact one_ne_zero))
      hi (congrFun h i)
  have hs : weight (rowMode f j) ≤ #Iᶜ := by
    refine card_le_card fun k hk => mem_compl.mpr fun h => (mem_filter.mp hk).2 ?_
    simp [rowMode, transform, hI k h]
  rw [card_compl, ZMod.card] at hs
  have ht' : weight (transform (rowMode f j)) ≤ tile T j := by
    refine card_le_card fun k hk => mem_filter.mpr ⟨mem_univ k, ht _ ?_⟩
    rw [row_transform]
    exact (mem_filter.mp hk).2
  have hu := Flags.prime_uncertainty hp (rowMode f j) hne
  have hc : #I ≤ p := (card_le_univ I).trans_eq (ZMod.card p)
  exact mem_filter.mpr ⟨mem_univ j, by omega⟩

end A36.Rows
