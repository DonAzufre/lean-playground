module

public import LeanPlayground.A36.Mirror.Entry
public import LeanPlayground.A36.Mirror.Envelope
public import LeanPlayground.A36.Mirror.PrimeTable
import Mathlib.Tactic.Ring

/-!
# Weighted and unweighted reflection estimates at a prime

Writing each entry with one inverse shell size per coordinate makes
the sums over the prime field identical to two-entry table sums.
-/

@[expose] public section

namespace A36.Mirror

open Finset PrimeTable
open scoped Classical

variable {p : ℕ} [hpr : Fact p.Prime]

omit hpr in
private theorem nz_le (x : ZMod p) : nz x ≤ 1 := by
  unfold nz
  split <;> decide

private theorem shell_sum (f : ℕ → ℝ) :
    (∑ x : ZMod p, f (nz x) / (p-1:ℝ)^(nz x)) = f 0 + f 1 := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast hpr.out.one_lt
  have he : (∑ x ∈ univ.erase (0 : ZMod p), f (nz x) / (p-1:ℝ)^(nz x)) =
      ∑ _x ∈ univ.erase (0 : ZMod p), f 1 / (p-1:ℝ) := by
    refine sum_congr rfl fun x hx => ?_
    simp [nz, (mem_erase.mp hx).1]
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod p)), he, sum_const, nsmul_eq_mul,
    card_erase_of_mem (mem_univ _), card_univ, ZMod.card, Nat.cast_sub hpr.out.one_le,
    Nat.cast_one, mul_div_cancel₀ _ (sub_pos.mpr hp).ne', add_comm]
  simp [nz]

private theorem shell_pair (f : ℕ → ℕ → ℝ) :
    (∑ x : ZMod p, ∑ y : ZMod p, f (nz x) (nz y) / (p-1:ℝ)^(nz x+nz y)) =
    f 0 0 + f 0 1 + f 1 0 + f 1 1 := by
  have hs (x : ZMod p) :
      (∑ y : ZMod p, f (nz x) (nz y) / (p-1:ℝ)^(nz x+nz y)) =
      (f (nz x) 0 + f (nz x) 1) / (p-1:ℝ)^nz x := by
    simp only [pow_add, mul_comm ((p-1:ℝ)^nz x), ← div_div, ← sum_div]
    rw [shell_sum (f (nz x))]
  simp_rw [hs]
  rw [shell_sum (p := p) (fun i => f i 0 + f i 1), add_assoc _ (f 1 0)]

private theorem prime_weighted (hp : 11 ≤ p) : Cert p (factor p) := by
  let l := (p-1:ℝ)
  have hl : 0 < l := sub_pos.mpr (by exact_mod_cast hpr.out.one_lt)
  refine ⟨fun χ z => H p l (decide (χ=1)) (nz z),
    fun x χ z => row p l (decide (χ=1)) (nz x) (nz z) / l^(nz x+nz z),
    fun x => total p l (nz x) / l^nz x,
    fun _ _ => H_pos hp _ _, ?_, ?_, ?_⟩
  · intro x χ z ψ
    let a := decide (χ=1)
    let b := decide (ψ=1)
    let f (u v : ℕ) := table p l a b (nz x+u) (nz z+v) *
      (H p l a v / H p l a (nz z)) / l^(nz x+nz z)
    refine le_trans (b := ∑ y : ZMod p, ∑ w : ZMod p, f (nz y) (nz w) / l^(nz y+nz w)) ?_ ?_
    · refine sum_le_sum fun y _ => sum_le_sum fun w _ => ?_
      refine le_trans (mul_le_mul_of_nonneg_right (kernel_le_entry hp χ ψ x y z w)
        (div_nonneg (H_pos hp _ _).le (H_pos hp _ _).le)) (le_of_eq ?_)
      simp only [f, entry, a, b, l, ← div_mul_eq_mul_div, div_div, ← pow_add]
      ring
    · rw [shell_pair (p := p) f]
      simp only [f, ← add_div]
      exact div_le_div_of_nonneg_right (table_row hp a b _ _ (nz_le x) (nz_le z)) (by positivity)
  · intro x χ
    let a := decide (χ=1)
    let f (j : ℕ) := row p l a (nz x) j / l^nz x
    calc
      _ = ∑ z : ZMod p, f (nz z) / l^nz z := by
        refine sum_congr rfl fun z _ => ?_
        simp only [pow_add, ← div_div, f, a]
      _ = _ := shell_sum (p := p) f
      _ ≤ _ := by
        rw [show f 0 + f 1 = (row p l a (nz x) 0 + row p l a (nz x) 1) / l^nz x from
          (add_div _ _ _).symm]
        exact div_le_div_of_nonneg_right (row_total hp _ _) (by positivity)
  · rw [shell_sum (p := p) (total p l)]
    exact total_bound hp

private theorem prime_env (hp : 11 ≤ p) : Envelope p (11/10) := by
  let l := (p-1:ℝ)
  have hl : 0 < l := sub_pos.mpr (by exact_mod_cast hpr.out.one_lt)
  let F (x y z w : ZMod p) := env p l (nz x+nz y) (nz z+nz w) /
    l^(nz x+nz y+(nz z+nz w))
  refine ⟨F, ?_, ?_⟩
  · intro x y z w χ ψ
    refine (kernel_le_entry hp χ ψ x y z w).trans ?_
    exact div_le_div_of_nonneg_right (table_env hp _ _ _ _
      (Nat.add_le_add (nz_le x) (nz_le y)) (Nat.add_le_add (nz_le z) (nz_le w))) (by positivity)
  let t (i : ℕ) := env p l i 0 + env p l i 1 + env p l i 1 + env p l i 2
  have hs (x y : ZMod p) : ∑ z, ∑ w, F x y z w = t (nz x+nz y) / l^(nz x+nz y) := by
    let f (u v : ℕ) := env p l (nz x+nz y) (u+v)
    calc
      _ = (∑ z : ZMod p, ∑ w : ZMod p, f (nz z) (nz w) / l^(nz z+nz w)) / l^(nz x+nz y) := by
        simp only [F, f, sum_div, div_div, ← pow_add, add_comm (nz x+nz y)]
      _ = _ := by rw [shell_pair (p := p) f]
  simp_rw [hs]
  rw [shell_pair (p := p) (fun i j => t (i+j))]
  exact env_bound hp

/-- A prime has both a weighted certificate and a common pointwise majorant. -/
theorem prime_cert (hp : 11 ≤ p) : Cert p (factor p) ∧ Envelope p (11/10) :=
  ⟨prime_weighted hp, prime_env hp⟩

end A36.Mirror
