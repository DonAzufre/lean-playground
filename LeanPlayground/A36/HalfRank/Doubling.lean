module

public import LeanPlayground.A36.HalfRank.Box
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-!
# A fixed decomposition of the triple box

Split every exponent into a multiple of `H` and a remainder. For each
choice of multiples, split the coefficients into three base-`2^H` digits.
The large factors then depend only on the unit complex generators and `H`.
-/

@[expose] public section

namespace A36.HalfRank

open Finset

private def block (b m : ℕ) (t : Fin 3) : ℕ := m / b ^ t.val % b

private theorem three_blocks {b m : ℕ} (hb : 0 < b) (hm : m < b ^ 3) :
    (m : ℂ) = ∑ t : Fin 3, (b : ℂ) ^ t.val * (block b m t : ℂ) := by
  have h : m / b ^ 2 < b := (Nat.div_lt_iff_lt_mul (pow_pos hb _)).mpr
    (by rw [← pow_succ']; exact hm)
  have h' : m = m % b + b * (m / b % b) + b ^ 2 * (m / b ^ 2 % b) := by
    rw [Nat.mod_eq_of_lt h, sq, ← Nat.div_div_eq_div_mul]
    calc
      m = m % b + b * (m / b) := (Nat.mod_add_div _ _).symm
      _ = m % b + b * (m / b % b + b * (m / b / b)) := by rw [Nat.mod_add_div (m / b) b]
      _ = _ := by ring
  rw [Fin.sum_univ_three]
  norm_num [block]
  exact_mod_cast h'

private def join (ι : Type) (H : ℕ) :
    ((ι → Fin 3) × (ι → Fin H)) ≃ (ι → Fin (3 * H)) :=
  (Equiv.arrowProdEquivProdArrow ι (fun _ => Fin 3) (fun _ => Fin H)).symm.trans
    (Equiv.arrowCongr (Equiv.refl ι) finProdFinEquiv)

/-- Every point of the triple box is a sum of the same fixed multiples
of points of the original box. -/
theorem doubling {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℂ) (hx : ∀ i, ‖x i‖ = 1)
    (H : ℕ) (hH : 0 < H) :
    ∃ c : ((ι → Fin 3) × Fin 3) → ℂ, (∀ j, ‖c j‖ ≤ (2 : ℝ) ^ (2 * H)) ∧
      ∀ z ∈ box x (3 * H), ∃ f : ((ι → Fin 3) × Fin 3) → ℂ,
        (∀ j, f j ∈ box x H) ∧ z = ∑ j, c j * f j := by
  let b := 2 ^ H
  have hb : 0 < b := hH.trans Nat.lt_two_pow_self
  refine ⟨fun j => (b : ℂ) ^ j.2.val * ∏ i, x i ^ (H * (j.1 i).val), ?_, ?_⟩
  · intro j
    simp only [norm_mul, norm_pow, Complex.norm_natCast, norm_prod, hx, one_pow,
      prod_const_one, mul_one]
    simp only [b, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    refine pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) ?_
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left H (Nat.le_of_lt_succ j.2.isLt)
  rintro z ⟨a, ha, rfl⟩
  let d (j : (ι → Fin 3) × Fin 3) (e : ι → Fin H) :=
    block b (a (join ι H (j.1, e))) j.2
  refine ⟨fun j => ∑ e, (d j e : ℂ) * ∏ i, x i ^ (e i).val,
    fun j => ⟨d j, fun _ => Nat.mod_lt _ hb, rfl⟩, ?_⟩
  rw [← Equiv.sum_comp (join ι H), Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun q _ => ?_
  simp only [mul_sum]
  rw [sum_comm (γ := Fin 3)]
  refine sum_congr rfl fun e _ => ?_
  have hm : a (join ι H (q,e)) < b ^ 3 := by
    rw [show b ^ 3 = 2 ^ (3 * H) by rw [Nat.mul_comm, pow_mul]]
    exact ha _
  rw [three_blocks hb hm, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  have he (i : ι) : (join ι H (q,e) i).val = (e i).val + H * (q i).val := rfl
  simp only [he, pow_add, prod_mul_distrib, d]
  ring

end A36.HalfRank
