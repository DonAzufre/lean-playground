module

public import LeanPlayground.A36.Mirror.Quad
import Mathlib.Data.Nat.Factorization.Induction

/-! # Collecting the selected prime powers -/

@[expose] public noncomputable section

namespace A36.Mirror

open Finset

theorem cert_one : Cert 1 1 := by
  refine ⟨fun _ _ => 1, fun _ _ _ => 1, fun _ => 1,
    fun _ _ => one_pos, ?_, ?_, ?_⟩
  · intro x χ z ψ
    have he (u : (ZMod 1)ˣ) : u.val = 1 := Subsingleton.elim _ _
    simp only [kernel, unitAvg, Fintype.sum_unique, he, map_one, Nat.totient_one, Nat.cast_one,
      inv_one, one_mul, div_one, mul_one, AddChar.norm_apply, le_refl]
  · intro _ _; simp
  · simp

private def Split (n : ℕ) : Prop :=
  ∃ a b : ℕ, ∃ _ : NeZero a, n = a*b ∧ a.Coprime b ∧ Cert a (∏ p ∈ n.primeFactors, factor p)

private theorem split_all
    (H : ∀ (p k : ℕ) [NeZero p], p.Prime → 11 ≤ p → 0 < k → Cert (p^k) (factor p))
    (n : ℕ) (hn : n ≠ 0) : Split n := by
  induction n using Nat.recOnPrimePow with
  | zero => exact False.elim (hn rfl)
  | one =>
    refine ⟨1,1,inferInstance,rfl,Nat.coprime_one_left _,?_⟩
    simpa using cert_one
  | prime_pow_mul t p k hp hpt hk ih =>
    have ht : t ≠ 0 := right_ne_zero_of_mul hn
    have : NeZero p := ⟨hp.ne_zero⟩
    have hpk := ((hp.coprime_iff_not_dvd).mpr hpt).pow_left k
    have hd := (Nat.disjoint_primeFactors (pow_ne_zero k hp.ne_zero) ht).mpr hpk
    obtain ⟨a,b,ha,he,hc,hcert⟩ := ih ht
    have hprod : (∏ q ∈ (p^k*t).primeFactors, factor q) =
        factor p * ∏ q ∈ t.primeFactors, factor q := by
      rw [Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) ht, prod_union hd,
        Nat.primeFactors_pow p hk.ne', hp.primeFactors, prod_singleton]
    have hg := Nat.coprime_mul_iff_right.mp (show (p^k).Coprime (a*b) from he ▸ hpk)
    by_cases hl : 11 ≤ p
    · refine ⟨p^k*a,b,inferInstance, by rw [he, Nat.mul_assoc],
        Nat.coprime_mul_iff_left.mpr ⟨hg.2,hc⟩,?_⟩
      rw [hprod]
      exact Cert.mul hg.1 (H p k hp hl hk) hcert
    · have hsmall : p ≤ 7 := by
        have h8 : p ≠ 8 := fun h => (by decide : ¬ Nat.Prime 8) (h ▸ hp)
        have h9 : p ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hp)
        have h10 : p ≠ 10 := fun h => (by decide : ¬ Nat.Prime 10) (h ▸ hp)
        omega
      refine ⟨a,p^k*b,ha, by rw [he, Nat.mul_left_comm],
        Nat.coprime_mul_iff_right.mpr ⟨hg.1.symm,hc⟩,?_⟩
      rw [hprod, show factor p = 1 from ite_eq_left hsmall, one_mul]
      exact hcert

/-- A single certificate at every selected prime power suffices. -/
theorem assemble (H : ∀ (p k : ℕ) [NeZero p], p.Prime → 11 ≤ p → 0 < k →
    Cert (p^k) (factor p)) {n : ℕ} [NeZero n] (ho : Odd n)
    (f g : ZMod n → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ‖∑ u : (ZMod n)ˣ, plain u f f g g‖ ≤
      (n.totient : ℝ) * (n:ℝ)^3 * ∏ p ∈ n.primeFactors, factor p := by
  obtain ⟨a,b,ha,rfl,hc,hcert⟩ := split_all H n (NeZero.ne n)
  have : NeZero b := ⟨right_ne_zero_of_mul (NeZero.ne (a*b))⟩
  exact hcert.bound hc (Nat.odd_mul.mp ho).2 f g hf hg

end A36.Mirror
