module

public import LeanPlayground.A36.Moment.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The even quadratic trace bound for sparse spatial supports -/

@[expose] public noncomputable section

namespace A36.Moment

open Finset ThreePrime Flags

variable {n : ℕ} [NeZero n]

private theorem add_diagonal (S T : Finset (ZMod n)) :
    main S T = (S.card:ℝ)*T.card^2 +
      ∑ x ∈ S, ∑ y ∈ S, if x = y then (0:ℝ) else
        ‖∑ k ∈ T, character (k*(x-y))‖^2 := by
  have h : (S.card:ℝ)*T.card^2 = ∑ _x ∈ S, (T.card:ℝ)^2 := by
    rw [sum_const, nsmul_eq_mul]
  rw [main, h, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_ite_eq_of_mem S x (fun _ => (T.card:ℝ)^2) hx, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y <;> simp [hxy]

theorem sparse_energy (ho : Odd n)
    (S T : Finset (ZMod n)) (hst : S.card = T.card)
    {a : ℝ} (ha : (S.card:ℝ) = a*n)
    (hcoset : ∀ (p d : ℕ) [NeZero p], 1 < p → d * p = n → ∀ i : ZMod n,
      2 * #{j : ZMod p | i + (d : ZMod n) * (j.val : ZMod n) ∈ S} ≤ p) :
    (∑ u : (ZMod n)ˣ, main S (twist u T)) ≤
      (n.totient:ℝ)*(n:ℝ)^3 * (a^2-a*(1-a)*(a/2)) := by
  have h := orbit_energy ho S T hcoset
  rw [← hst, ha] at h
  simp_rw [add_diagonal, card_twist, ← hst, ha, sum_add_distrib, sum_const,
    card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
  linarith only [h]

private theorem optimize {a d : ℝ} (ha : a ≤ 1/2) :
    let b := 1/(1-a/2)
    (b-1)^2*a + b*(2-b)*a^2 - b^2*a*(1-a)*(a/2) + b^2*d =
      a^2/(2-a) + d/(1-a/2)^2 := by
  have h₁ : 0 < 1-a/2 := by linarith
  have h₂ : 0 < 2-a := by linarith
  dsimp
  field_simp
  ring

/-- On a half-sparse support, optimize the shift for the ordinary second trace. -/
theorem sparse {ι : Type} [Fintype ι] (ho : Odd n)
    (S T : Finset (ZMod n)) (hS : ∀ x, -x ∈ S ↔ x ∈ S)
    (hT : ∀ x, -x ∈ T ↔ x ∈ T) (hst : S.card = T.card)
    {a : ℝ} (ha : (S.card:ℝ) = a*n) (hhalf : a ≤ 1/2)
    (hcoset : ∀ (p d : ℕ) [NeZero p], 1 < p → d * p = n → ∀ i : ZMod n,
      2 * #{j : ZMod p | i + (d : ZMod n) * (j.val : ZMod n) ∈ S} ≤ p)
    (f : ι → ZMod n → ℂ) (hli : LinearIndependent ℂ f)
    (he : ∀ i j, f i (-j) = f i j) (hs : ∀ i j, f i j ≠ 0 → j ∈ S)
    (ht : ∀ i j, transform (f i) j ≠ 0 → j ∈ T) (hmirror : MirrorBound n) :
    2*(Fintype.card ι:ℝ)/n ≤ a^2/(2-a)+a/Real.sqrt n+
      ((∏ p ∈ n.primeFactors, Mirror.factor p)/16)/(1-a/2)^2 := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have ha' : 0 ≤ a := nonneg_of_mul_nonneg_left
    (ha ▸ Nat.cast_nonneg (α := ℝ) S.card) hn
  have h : 0 < 1-a/2 := by linarith
  have hb : 1 ≤ 1/(1-a/2) := (le_div_iff₀ h).mpr (by linarith)
  have hb' : 1/(1-a/2) ≤ 4/3 := (div_le_iff₀ h).mpr (by linarith)
  refine (bound (t := a/2) ho S T hS hT hst ha hb hb' f hli he hs ht
    (sparse_energy ho S T hst ha hcoset) hmirror).trans_eq ?_
  rw [add_right_comm, optimize hhalf, add_right_comm]

end A36.Moment
