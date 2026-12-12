module

public import LeanPlayground.A36.Moment.Sparse
public import LeanPlayground.A36.Moment.Certificate
public import LeanPlayground.A36.Flags.Two
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Exclusion of orders with six through twelve distinct prime divisors

Apply the even trace estimate to the two bands. Each has dimension
strictly below one eighth of the totient by the integer certificate,
whereas the two together must reach one quarter of the totient.
-/

@[expose] public section

namespace A36.Moment

open Finset Flags Model

variable {n : ℕ} [NeZero n]

private theorem choose_row {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ∃ i : ℕ, i < 6 ∧ ref i ≤ p ∧ (i = 5 ∨ (i ≠ 5 ∧ ref i = p)) := by
  by_cases h : p < 17
  · have hsmall : ∀ q : Fin 17, q.val.Prime → 3 ≤ q.val →
        ∃ i : Fin 5, ref i.val = q.val := by decide +kernel
    have hp' : 3 ≤ p := by
      have := hp.two_le
      obtain ⟨k,hk⟩ := ho
      omega
    obtain ⟨i,hi⟩ := hsmall ⟨p,h⟩ hp hp'
    exact ⟨i.val, by omega, le_of_eq hi, .inr ⟨by omega,hi⟩⟩
  · exact ⟨5, by decide, le_of_not_gt h, .inl rfl⟩

private theorem band_size (hn : 1 < n) (ho : Odd n)
    (h6 : 6 ≤ n.primeFactors.card) (h12 : n.primeFactors.card ≤ 12)
    {S T : Finset (ZMod n)} {r : ℕ} (h : Band S T r)
    (hmirror : MirrorBound n) : 8*r < n.totient := by
  have hp := Nat.minFac_prime hn.ne'
  have hd := Nat.minFac_dvd n
  have hop := ho.of_dvd_nat hd
  obtain ⟨i,hi,hmin,hrow⟩ := choose_row hp hop
  let : NeZero n.minFac := ⟨hp.ne_zero⟩
  have heq : (n/n.minFac)*n.minFac = n := Nat.div_mul_cancel hd
  have hsize := h.density_bound hop hp.one_lt heq
  rw [← h.size] at hsize
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hp' : 0 < (n.minFac:ℝ) := Nat.cast_pos.mpr hp.pos
  let a := (S.card:ℝ)/n
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ (numer i:ℝ)/denom i := by
    unfold a
    have hs : 2*(n.minFac:ℝ)*S.card ≤ ((n.minFac-1:ℕ):ℝ)*n := by exact_mod_cast hsize
    rcases hrow with rfl | ⟨h5,he⟩
    · change _ ≤ ((17:ℕ):ℝ)/((34:ℕ):ℝ)
      have hlt : ((n.minFac-1:ℕ):ℝ) ≤ n.minFac := Nat.cast_le.mpr (Nat.sub_le _ _)
      rw [div_le_div_iff₀ hn' (by norm_num)]
      apply le_of_mul_le_mul_left _ hp'
      push_cast
      linarith only [hs, mul_le_mul_of_nonneg_right hlt hn'.le]
    · rw [numer, denom, ite_eq_right h5, he, Nat.cast_mul, Nat.cast_ofNat,
        div_le_div_iff₀ hn' (by positivity)]
      linarith only [hs]
  obtain ⟨f,hli,he,hs,ht⟩ := h.space
  have ht' := sparse ho S T h.reflected h.even h.size
    (show (S.card:ℝ) = a*n from (div_mul_cancel₀ _ hn'.ne').symm)
    (ha'.trans (half hi)) h.sparse f hli he hs ht hmirror
  have hnum := ht'.trans_lt (certificate (NeZero.pos n) hmin hi h6 h12 ha ha')
  rw [Fintype.card_fin, div_lt_div_iff₀ hn' (by positivity)] at hnum
  have hreal : 8*(r:ℝ) < n.totient := by
    apply lt_of_mul_lt_mul_right _ hn'.le
    linarith only [hnum]
  exact_mod_cast hreal

/-- Under the reflection estimate, the two sparse bands exclude every
remaining order below thirteen distinct prime divisors. -/
theorem thirteen_primes (hn : 1 < n) (ho : Odd n) (h6 : 6 ≤ n.primeFactors.card)
    (hob : Flags.Obstruction n) (hmirror : MirrorBound n) : 13 ≤ n.primeFactors.card := by
  by_contra! h
  obtain ⟨S,T,U,V,a,b,hs,hu,_,hr⟩ := hob
  have ha := band_size hn ho h6 (by omega) hs hmirror
  have hb := band_size hn ho h6 (by omega) hu hmirror
  omega

end A36.Moment
