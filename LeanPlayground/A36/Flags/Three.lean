module

public import LeanPlayground.A36.Flags.Two
public import LeanPlayground.A36.Flags.Pair
public import LeanPlayground.A36.Flags.EfronStein
public import LeanPlayground.A36.Flags.TripleBound
public import LeanPlayground.A36.Flags.ThreeShape
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Combining the three prime-power directions -/

@[expose] public section

namespace A36.Flags

open Finset

variable {n : ℕ} [NeZero n]

theorem pair_axis {p m k : ℕ} (hp : Nat.Prime p) (ho : Odd n)
    (hn : n = m*(p^k*p)) (hc : m.Coprime (p^k*p))
    {S T U V : Finset (ZMod n)} {a b : ℕ}
    (hS : Band S T a) (hU : Band U V b) (hTU : Disjoint T V) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    ((2:ℝ)*(a+b)-1)*(2*p/(p-1:ℝ)) ≤ second (p^k*p) T + second (p^k*p) V := by
  subst n
  have hp' : NeZero p := ⟨hp.ne_zero⟩
  have hm : NeZero m := ⟨left_ne_zero_of_mul (NeZero.ne (m*(p^k*p)))⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hm',hk⟩ := Nat.odd_mul.mp ho
  exact pair_bound hm' (Nat.odd_mul.mp hk).2 ⟨k,rfl⟩ hc hS hU hTU

private theorem three_upper {p A B C : ℕ} [NeZero A] [NeZero B] [NeZero C] [NeZero p]
    (hp : Nat.Prime p) (hpo : Odd p) (hpN : p ∣ n)
    (hn : n = A*B*C) (hab : A.Coprime B) (hac : A.Coprime C) (hbc : B.Coprime C)
    {S T : Finset (ZMod n)} {a : ℕ} (h : Band S T a) :
    second A T + second B T + second C T ≤
      (n:ℝ) * (((p:ℝ)-1)/(2*p)) * (2+((p:ℝ)-1)/(2*p)) := by
  have hsize := h.density_bound hpo hp.one_lt (Nat.div_mul_cancel hpN)
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  let α := ((p:ℝ)-1)/(2*p)
  have ht : (T.card:ℝ) ≤ n * α := by
    unfold α
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm, mul_comm (n:ℝ)]
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.pos]
    exact_mod_cast hsize
  refine (efron_stein hn hab hac hbc T).trans ?_
  change _ ≤ (n : ℝ)*α*(2+α)
  calc
    _ ≤ 2*((n:ℝ)*α) + ((n:ℝ)*α)^2/n := by gcongr
    _ = _ := by field_simp

omit [NeZero n] in
private theorem totient_real {p q l i j k : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hl : Nat.Prime l) (hpq : p < q) (hql : q < l)
    (hn : n = (p^i*p)*(q^j*q)*(l^k*l)) :
    (n:ℝ)*(((p:ℝ)-1)/p * ((q:ℝ)-1)/q * ((l:ℝ)-1)/l) = n.totient := by
  rw [hn, totient_triple hp hq hl hpq hql]
  have := hp.pos
  have := hq.pos
  have := hl.pos
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  push_cast [hp.pos, hq.pos, hl.pos]
  field_simp

set_option maxHeartbeats 800000 in
/-- An odd order with exactly three distinct prime divisors cannot
satisfy the two-band obstruction, regardless of their exponents. -/
theorem no_three (hn : 5 ≤ n) (ho : Odd n) (hc : n.primeFactors.card = 3)
    (h : Obstruction n) : False := by
  obtain ⟨p,q,l,i,j,k,hp,hq,hl,hpq,hql,he⟩ := shape_triple hn ho hc
  let A := p^i*p
  let B := q^j*q
  let C := l^k*l
  have hep : n = (B*C)*A := he.trans (by unfold A B C; ring)
  have heq : n = (A*C)*B := he.trans (by unfold A B C; ring)
  have hpo := (Nat.odd_mul.mp (Nat.odd_mul.mp (hep ▸ ho : Odd ((B*C)*(p^i*p)))).2).2
  have hqo := (Nat.odd_mul.mp (Nat.odd_mul.mp (heq ▸ ho : Odd ((A*C)*(q^j*q)))).2).2
  have hlo := (Nat.odd_mul.mp (Nat.odd_mul.mp (he ▸ ho : Odd ((A*B)*(l^k*l)))).2).2
  have hp3 : 3 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp hpo; omega
  have hq5 : p+2 ≤ q := by have := Nat.odd_iff.mp hpo; have := Nat.odd_iff.mp hqo; omega
  have hl7 : q+2 ≤ l := by have := Nat.odd_iff.mp hqo; have := Nat.odd_iff.mp hlo; omega
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero l := ⟨hl.ne_zero⟩
  have hab : A.Coprime B := by
    simpa only [A,B,pow_succ] using ((Nat.coprime_primes hp hq).mpr hpq.ne).pow (i+1) (j+1)
  have hac : A.Coprime C := by
    simpa only [A,C,pow_succ] using
      ((Nat.coprime_primes hp hl).mpr (hpq.trans hql).ne).pow (i+1) (k+1)
  have hbc : B.Coprime C := by
    simpa only [B,C,pow_succ] using ((Nat.coprime_primes hq hl).mpr hql.ne).pow (j+1) (k+1)
  have hpn : p ∣ n := he.symm ▸ dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hpql : p*q*l ≤ n := by
    rw [he]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by positivity))
      (Nat.le_mul_of_pos_left _ (pow_pos hq.pos _))) (Nat.le_mul_of_pos_left _ (pow_pos hl.pos _))
  obtain ⟨S,T,U,V,a,b,hS,hU,hTU,hphi⟩ := h
  have h₁ := pair_axis hp ho hep (hab.symm.mul_left hac.symm) hS hU hTU
  have h₂ := pair_axis hq ho heq (hab.mul_left hbc.symm) hS hU hTU
  have h₃ := pair_axis hl ho he (hac.mul_left hbc) hS hU hTU
  have h₄ := three_upper hp hpo hpn he hab hac hbc hS
  have h₅ := three_upper hp hpo hpn he hab hac hbc hU
  have low := triple_bound hp3 hq5 hl7 hpql
  dsimp only at low
  rw [totient_real hp hq hl hpq hql he] at low
  have hphi' : (n.totient:ℝ) ≤ 4*((a:ℝ)+b) := by exact_mod_cast hphi
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hq1 : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have hl1 : (1:ℝ) < l := by exact_mod_cast hl.one_lt
  have cmp := mul_le_mul_of_nonneg_right
    (show (n.totient:ℝ)/2 - 1 ≤ 2*((a:ℝ)+b) - 1 by linarith only [hphi'])
    (show 0 ≤ 2*p/(p-1:ℝ)+2*q/(q-1:ℝ)+2*l/(l-1:ℝ) by positivity)
  linarith only [low,cmp,h₁,h₂,h₃,h₄,h₅]

end A36.Flags
