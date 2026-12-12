module

public import LeanPlayground.A36.HalfRank.Box
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Shifted sums inside a polynomial box -/

@[expose] public noncomputable section

namespace A36.HalfRank

open Finset

variable {ι μ : Type} [Fintype ι] [DecidableEq ι] [Fintype μ] {H : ℕ} {x : ι → ℂ}

theorem box_zero (x : ι → ℂ) (H : ℕ) : 0 ∈ box x H :=
  ⟨fun _ => 0, fun _ => by positivity, by simp⟩

theorem box_one (x : ι → ℂ) (hH : 0 < H) : 1 ∈ box x H := by
  let e : ι → Fin H := fun _ => ⟨0, hH⟩
  refine ⟨fun i => if e = i then 1 else 0, fun i => ?_, ?_⟩
  · dsimp only
    split
    · exact one_lt_pow₀ (by decide) hH.ne'
    · positivity
  · simp [ite_mul, e]

theorem box_finite (x : ι → ℂ) (H : ℕ) : (box x H).Finite := by
  let F (a : (ι → Fin H) → Fin (2^H)) := ∑ e, ((a e).val:ℂ) * ∏ i, x i ^ (e i).val
  apply (Set.finite_range F).subset
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨fun e => ⟨a e, ha e⟩, rfl⟩

theorem box_norm (hx : ∀ i, ‖x i‖ = 1) (he : H^Fintype.card ι ≤ 2^H)
    {z : ℂ} (hz : z ∈ box x H) : ‖z‖ ≤ (2:ℝ)^(2*H) := by
  obtain ⟨a, ha, rfl⟩ := hz
  rw [two_mul, pow_add]
  refine (norm_sum_le _ _).trans ?_
  have hc : (Fintype.card (ι → Fin H) : ℝ) ≤ 2^H := by
    simpa using (show (↑(H^Fintype.card ι) : ℝ) ≤ 2^H by exact_mod_cast he)
  calc
    _ ≤ ∑ _ : (ι → Fin H), (2:ℝ)^H := by
      refine sum_le_sum fun e _ => ?_
      simp only [norm_mul, norm_prod, norm_pow, hx, one_pow, prod_const_one,
        mul_one, Complex.norm_natCast]
      exact_mod_cast (ha e).le
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ 2^H)

/-- Translate each polynomial by a monomial and collect terms at each exponent. -/
theorem shift_sum (x : ι → ℂ) (he : H^Fintype.card ι ≤ 2^H)
    (hμ : Fintype.card μ ≤ 2^H) (u : μ → ℂ) (hu : ∀ i, u i ∈ box x H)
    (b : μ → ι → ℕ) (hb : ∀ j i, b j i ≤ H) :
    (∑ j, u j * ∏ i, x i ^ b j i) ∈ box x (3*H) := by
  choose a ha hua using hu
  let E (j : μ) (e : ι → Fin H) : ι → Fin (3*H) :=
    fun i => ⟨(e i).val + b j i, by have := hb j i; have := (e i).isLt; omega⟩
  let c (f : ι → Fin (3*H)) (j : μ) (e : ι → Fin H) :=
    if E j e = f then a j e else 0
  refine ⟨fun f => ∑ j, ∑ e, c f j e, fun f => ?_, ?_⟩
  · calc
      _ ≤ ∑ _ : μ, 2^H * (2^H-1) := by
        refine sum_le_sum fun j _ => ?_
        calc
          _ ≤ ∑ _ : (ι → Fin H), (2^H-1) := by
            refine sum_le_sum fun e _ => ?_
            have := ha j e
            unfold c
            split <;> omega
          _ ≤ _ := by simpa using Nat.mul_le_mul_right (2^H-1) he
      _ ≤ 2^H * (2^H * (2^H-1)) := by simpa using Nat.mul_le_mul_right (2^H*(2^H-1)) hμ
      _ < 2^H * (2^H * 2^H) := by
        have hp : 0 < 2^H := by positivity
        exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (by omega) hp) hp
      _ = 2^(3*H) := by rw [← pow_add, ← pow_add]; congr 1; omega
  · simp only [hua, Nat.cast_sum, sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    simp [c, ite_mul, E, pow_add, prod_mul_distrib, mul_assoc]

end A36.HalfRank
