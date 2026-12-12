module

public import LeanPlayground.A36.Flags.Pair
public import LeanPlayground.A36.Flags.Complement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Joint cost of a prime-power axis and its complement

The same slice excess bounds a second moment from below on the axis
and from above on its complement. The two bands can share at most one
rounding correction on the central slice.
-/

@[expose] public section

namespace A36.Flags

open Finset

private theorem one_axis {p m d : ℕ} [NeZero m] [NeZero p] [NeZero (d*p)]
    (hp : Nat.Prime p) (hm : Odd m) (hpo : Odd p) (hd : ∃ k, d = p ^ k)
    (hc : m.Coprime (d*p)) {S T : Finset (ZMod (m*(d*p)))} {a : ℕ}
    (h : Band S T a) {t : ℝ} (ht : t ≤ 1/2) (ht' : (T.card : ℝ) ≤ ((m*(d*p) : ℕ) : ℝ)*t) :
    ∃ e : ℕ, 2*a ≤ e + (if d*(p+1)/2 < slice hc T 0 then 1 else 0) ∧
      second m T - second (d*p) T ≤
        T.card - (2-t) * (e : ℝ) * (2*p/(p-1 : ℝ)) := by
  let : Fact p.Prime := ⟨hp⟩
  let e := ∑ l, (slice hc T l - d*(p+1)/2)
  refine ⟨e, ?_, ?_⟩
  · obtain ⟨f, hli, he, hs, hft⟩ := h.space
    simpa only [Fintype.card_fin] using dimension hm hpo hd hc S T h.even
      (h.sparse p (m*d) hp.one_lt (Nat.mul_assoc _ _ _)) f hli he hs hft
  have hn : 0 < ((m*(d*p) : ℕ) : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hρ : (T.card : ℝ) / ((m*(d*p) : ℕ) : ℝ) ≤ t := by
    rw [div_le_iff₀ hn, mul_comm t]
    exact ht'
  have hT : 2*T.card ≤ m*(d*p) := by
    have hb := mul_le_mul_of_nonneg_left ht hn.le
    have : 2 * (T.card : ℝ) ≤ ((m*(d*p) : ℕ) : ℝ) := by linarith only [ht', hb]
    exact_mod_cast this
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpos : 0 < (p : ℝ) - 1 := sub_pos.mpr hp'
  have h₁ := excess_second hc hpo T
  have h₂ := complement hc hpo hp.one_lt T hT
  rw [← Nat.cast_sum] at h₁ h₂
  have hlow : (e : ℝ) * (2*p/(p-1 : ℝ)) ≤ second (d*p) T := by
    rw [← mul_div_assoc, div_le_iff₀ hpos, mul_comm, mul_comm _ ((p : ℝ)-1)]
    exact h₁
  have hscale := mul_le_mul_of_nonneg_right hρ
    (show 0 ≤ (e : ℝ) * (2*p/(p-1 : ℝ)) by positivity)
  change second m T ≤ T.card -
    (1-(T.card : ℝ) / ((m*(d*p) : ℕ) : ℝ)) * (e : ℝ) * (2*p/(p-1 : ℝ)) at h₂
  linarith only [hlow, hscale, h₂]

/-- The pair of complementary second moments is controlled by the joint
dimension of two bands with disjoint Fourier supports and a common density
bound `t`. -/
theorem axis_cost {n : ℕ} [NeZero n] {p m k : ℕ} [NeZero m] [NeZero p]
    (hp : Nat.Prime p) (ho : Odd n) (hn : n = m*(p^k*p)) (hc : m.Coprime (p^k*p))
    {S T U Y : Finset (ZMod n)} {a b : ℕ} (h : Band S T a) (g : Band U Y b)
    (hd : Disjoint T Y) {t : ℝ} (ht : t ≤ 1/2)
    (ht' : (T.card : ℝ) ≤ n*t) (hy' : (Y.card : ℝ) ≤ n*t) :
    let X := (T.card : ℝ)
    let Z := (Y.card : ℝ)
    (X - second (p^k*p) T + second m T - X^2/n) +
      (Z - second (p^k*p) Y + second m Y - Z^2/n) ≤
    2*X - X^2/n + (2*Z - Z^2/n) - (2-t)*(2*((a : ℝ)+b)-1)*(2*p/(p-1 : ℝ)) := by
  subst n
  dsimp only
  obtain ⟨hm, hpow⟩ := Nat.odd_mul.mp ho
  have hpo := (Nat.odd_mul.mp hpow).2
  obtain ⟨e, he, hT⟩ := one_axis hp hm hpo ⟨k, rfl⟩ hc h ht ht'
  obtain ⟨f, hf, hY⟩ := one_axis hp hm hpo ⟨k, rfl⟩ hc g ht hy'
  have hcen := central hc T Y hd
  have hcard : 2*((a : ℝ)+b) ≤ (e : ℝ)+f+1 := by
    exact_mod_cast (show 2*(a+b) ≤ e+f+1 by omega)
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpos : 0 < (p : ℝ) - 1 := sub_pos.mpr hp'
  have hmul := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr hcard)
    (show 0 ≤ (2-t)*(2*p/(p-1 : ℝ)) from mul_nonneg (by linarith) (by positivity))
  linarith only [hT, hY, hmul]

end A36.Flags
