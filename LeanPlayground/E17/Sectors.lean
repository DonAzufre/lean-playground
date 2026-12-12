module

public import LeanPlayground.E17.Blocks

/-!
# Reading one of two bits of a four-level antisymmetric state

Group the six unordered pairs by their nonzero binary difference. Each
sector is a mixture of two singlets with that difference. Reading a bit
which is the same on the two endpoints reveals the edge while preserving
its entanglement on the remaining bit.
-/

@[expose] public noncomputable section
namespace E17.Weak
open Matrix

def diff (i j : Fin 4) := Nat.xor i.val j.val

/-- Sector e has binary difference e+1. -/
def sector (e : Fin 3) : Bi (Fin 4) :=
  Matrix.of fun x y => if diff x.1 x.2 = e.val+1 then wedge 4 x y / 4 else 0

def q (i : Fin 4) : ℝ := if i.val < 2 then 1 else -1

def sign (e : Fin 3) : ℝ := if e = 0 then 1 else -1

def wins (b : Bool) (e : Fin 3) : Bool := decide (e = if b then 1 else 0)

theorem q_unit (x : Fin 4) : q x * q x = 1 := by
  unfold q
  split <;> norm_num

private theorem diag_wedge (i : Fin 4) (y : Fin 4 × Fin 4) :
    wedge 4 (i,i) y = 0 := by
  simp [wedge, and_comm]

theorem rho_sectors : rho 4 = (1/3:ℝ) • ∑ e, sector e := by
  have cases' : ∀ i j : Fin 4, i = j ∨ diff i j = 1 ∨ diff i j = 2 ∨ diff i j = 3 := by
    decide +kernel
  ext ⟨i,j⟩ y
  rw [Matrix.smul_apply, Matrix.sum_apply, Fin.sum_univ_three]
  rcases cases' i j with rfl|h|h|h
  · simp [rho, sector, diag_wedge]
  all_goals
    norm_num [rho, sector, h, Complex.real_smul]
    ring

private theorem diff_sign (e : Fin 3) (i j : Fin 4) (h : diff i j = e.val+1) :
    q i * q j = sign e := by
  have hiff : ∀ (a : Fin 3) (x y : Fin 4), diff x y = a.val+1 →
      ((x.val < 2 ↔ y.val < 2) ↔ a = 0) := by decide +kernel
  simp only [sign, ← hiff e i j h]
  by_cases hi : i.val < 2 <;> by_cases hj : j.val < 2 <;> simp [q, hi, hj]

theorem sector_sign (e : Fin 3) (x y : Fin 4 × Fin 4) (h : sector e x y ≠ 0) :
    q x.1 * q x.2 = sign e ∧ q y.1 * q y.2 = sign e := by
  have hd : diff x.1 x.2 = e.val+1 := by
    by_contra hc
    exact h (by simp [sector, hc])
  have hs := diff_sign e x.1 x.2 hd
  refine ⟨hs, ?_⟩
  by_cases h₁ : x.1 = y.1 ∧ x.2 = y.2
  · rwa [← h₁.1, ← h₁.2]
  by_cases h₂ : x.1 = y.2 ∧ x.2 = y.1
  · rwa [← h₂.1, ← h₂.2, mul_comm]
  exact (h (by simp [sector, wedge, h₁, h₂])).elim

/-- With b = false read the high bit, otherwise the low bit. -/
def slot (b j : Bool) (x : Fin 2) : Fin 4 :=
  if b then ⟨2*x.val + j.toNat, by cases j <;> simp <;> omega⟩
  else ⟨2*j.toNat + x.val, by cases j <;> simp <;> omega⟩

def readBit (b j : Bool) : Matrix (Fin 2) (Fin 4) ℂ :=
  Matrix.of fun x y => if slot b j x = y then 1 else 0

private theorem slot_unique : ∀ (b : Bool) (j : Bool) (x y : Fin 2),
    slot b j x = slot b j y ↔ x = y := by decide +kernel

private theorem gram_entry (b j : Bool) (x y : Fin 4) :
    ((readBit b j)ᴴ * readBit b j) x y =
      ↑(∑ i : Fin 2, if slot b j i = x ∧ slot b j i = y then 1 else (0 : ℕ)) := by
  rw [Matrix.mul_apply, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : slot b j i = x <;> by_cases hy : slot b j i = y <;>
    simp [readBit, hx, hy]

theorem read_complete (b : Bool) : Complete (readBit b) := by
  have h : ∀ (a : Bool) (x y : Fin 4),
      (∑ j : Bool, ∑ i : Fin 2, if slot a j i = x ∧ slot a j i = y then 1 else (0:ℕ)) =
        if x = y then 1 else 0 := by
    simp only [Fintype.sum_bool, Fin.sum_univ_two]
    decide +kernel
  unfold Complete
  ext x y
  rw [Matrix.sum_apply]
  simp only [gram_entry, ← Nat.cast_sum, h]
  by_cases he : x = y <;> simp [he, Matrix.one_apply]

private theorem read_entry (b j l : Bool) (R : Bi (Fin 4)) (x y : Fin 2 × Fin 2) :
    act (readBit b j) (readBit b l) R x y =
      R (slot b j x.1, slot b l x.2) (slot b j y.1, slot b l y.2) := by
  rcases x with ⟨x₁,x₂⟩
  rcases y with ⟨y₁,y₂⟩
  simp [act, Matrix.mul_apply, Fintype.sum_prod_type, readBit,
    ite_mul, mul_ite, apply_ite (star : ℂ → ℂ)]

theorem read_same (b j : Bool) (e : Fin 3) :
    act (readBit b j) (readBit b j) (sector e) =
      (if wins b e then (1/2:ℝ) • rho 2 else 0) := by
  have hd : ∀ (a r : Bool) (u : Fin 3) (x y : Fin 2), x ≠ y →
      (diff (slot a r x) (slot a r y) = u.val+1 ↔ wins a u) := by decide +kernel
  ext ⟨x,y⟩ z
  rw [read_entry]
  by_cases h : x = y
  · subst y
    by_cases w : wins b e <;> simp [sector, w, rho, wedge, and_comm]
  by_cases w : wins b e
  · have h₁ := (hd b j e x y h).mpr w
    norm_num [sector, h₁, w, rho, wedge, slot_unique, Complex.real_smul]
    ring
  · have h₁ := mt (hd b j e x y h).mp w
    simp [sector, h₁, w]

private theorem diag_entry (e : Fin 3) (i j : Fin 4) :
    sector e (i,j) (i,j) = ↑(if diff i j = e.val+1 then 1 else (0 : ℕ)) * (1/4 : ℂ) := by
  by_cases h : diff i j = e.val+1
  · have hn : i ≠ j := by
      have hx : ∀ (u : Fin 3) (a b : Fin 4), diff a b = u.val+1 → a ≠ b := by decide +kernel
      exact hx e i j h
    simp [sector, h, wedge, hn]
  · simp [sector, h]

theorem read_fail_real (b j l : Bool) (e : Fin 3) (x : Fin 2 × Fin 2) :
    ((act (readBit b j) (readBit b l) (sector e) x x).re : ℂ) =
      act (readBit b j) (readBit b l) (sector e) x x := by
  rw [read_entry, diag_entry]
  split <;> norm_num [Complex.div_re, Complex.normSq_ofNat]

theorem read_fail_nonneg (b j l : Bool) (e : Fin 3) (x : Fin 2 × Fin 2) :
    0 ≤ (act (readBit b j) (readBit b l) (sector e) x x).re := by
  rw [read_entry, diag_entry]
  split <;> norm_num [Complex.div_re, Complex.normSq_ofNat]

theorem read_fail (b j l : Bool) (e : Fin 3) (h : j ≠ l) :
    (∑ x : Fin 2, ∑ y : Fin 2, (act (readBit b j) (readBit b l) (sector e) (x,y) (x,y)).re) =
      if wins b e then 0 else 1/2 := by
  have hc : ∀ (a r s : Bool) (u : Fin 3), r ≠ s →
      (∑ x : Fin 2, ∑ y : Fin 2,
        if diff (slot a r x) (slot a s y) = u.val+1 then 1 else (0:ℕ)) =
        if wins a u then 0 else 2 := by
    simp only [Fin.sum_univ_two]
    decide +kernel
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, read_fail_real]
  simp only [read_entry, diag_entry, ← Finset.sum_mul,
    ← Nat.cast_sum, hc b j l e h]
  by_cases hw : wins b e <;> norm_num [hw]

end E17.Weak
