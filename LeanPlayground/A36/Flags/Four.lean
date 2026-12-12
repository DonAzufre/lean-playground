module

public import LeanPlayground.A36.Flags.MultipleThree
public import LeanPlayground.A36.Flags.FourShape
public import LeanPlayground.A36.Flags.FourBound
public import LeanPlayground.A36.Flags.Anova
public import LeanPlayground.A36.Flags.AxisCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Four distinct prime factors

For orders prime to three, add the four estimates for complementary
directions. Orders divisible by three are handled by row projection.
All prime exponents may be arbitrary positive integers.
-/

@[expose] public section

namespace A36.Flags

open Finset

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem total_cost {t X : ℝ} (hn : (0:ℝ) < n) (ht : t ≤ 1/2)
    (hX : X ≤ n*t) :
    4*(2*X-X^2/n)-2*(X-X^2/n) ≤ 2*n*t*(3-t) := by
  have h := mul_nonneg (sub_nonneg.mpr hX)
    (show 0 ≤ 3*(n:ℝ)-n*t-X by linarith [mul_le_mul_of_nonneg_left ht hn.le])
  field_simp
  linarith only [h]

omit [NeZero n] in
private theorem ratio_quad {p q l r a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hl : l.Prime) (hr : r.Prime)
    (hpq : p < q) (hql : q < l) (hlr : l < r)
    (hn : n = (p^a*p)*(q^b*q)*(l^c*l)*(r^d*r)) :
    (n:ℝ)*(((p:ℝ)-1)/p * ((q:ℝ)-1)/q * ((l:ℝ)-1)/l * ((r:ℝ)-1)/r) = n.totient := by
  rw [hn, totient_quad hp hq hl hr hpq hql hlr]
  have := hp.pos
  have := hq.pos
  have := hl.pos
  have := hr.pos
  push_cast [hp.pos,hq.pos,hl.pos,hr.pos]
  field_simp

theorem Band.real_density {p : ℕ} [NeZero p] (hp : Odd p)
    (hp1 : 1 < p) (hpn : p ∣ n)
    {S T : Finset (ZMod n)} {a : ℕ} (h : Band S T a) :
    (T.card:ℝ) ≤ n * (((p:ℝ)-1)/(2*p)) := by
  have hsize := h.density_bound hp hp1 (Nat.div_mul_cancel hpn)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm, mul_comm (n:ℝ)]
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp1.le]
  exact_mod_cast hsize

private theorem cp {p q : ℕ} (a b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (p^a*p).Coprime (q^b*q) := by
  rw [← pow_succ, ← pow_succ]
  exact ((Nat.coprime_primes hp hq).mpr hpq.ne).pow _ _

set_option maxHeartbeats 1600000 in
/-- Four distinct prime factors are incompatible with the two-band
obstruction, for all odd orders. -/
theorem no_four (hn : 5 ≤ n) (ho : Odd n) (hc : n.primeFactors.card = 4)
    (h : Obstruction n) : False := by
  by_cases h3 : 3 ∣ n
  · exact (four_ratio hn ho hc).not_gt (multiple_three ho (shape_four hn ho hc.ge) h3 h).1
  obtain ⟨p,q,l,r,i,j,k,m,hp,hq,hl,hr,hpq,hql,hlr,he⟩ := shape_quad hn ho hc
  let A := p^i*p
  let B := q^j*q
  let C := l^k*l
  let D := r^m*r
  have hpn : p ∣ n := he.symm ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  have hpo := ho.of_dvd_nat hpn
  have hqo := ho.of_dvd_nat (show q ∣ n from he.symm ▸ dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _) _)
  have hlo := ho.of_dvd_nat (show l ∣ n from he.symm ▸ dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _)
  have hro := ho.of_dvd_nat (show r ∣ n from he.symm ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    have := Nat.odd_iff.mp hpo
    have hne : p ≠ 3 := fun h' => h3 (h' ▸ hpn)
    omega
  have hq7 : p+2 ≤ q := by have := Nat.odd_iff.mp hpo; have := Nat.odd_iff.mp hqo; omega
  have hl9 : q+2 ≤ l := by have := Nat.odd_iff.mp hqo; have := Nat.odd_iff.mp hlo; omega
  have hr11 : l+2 ≤ r := by have := Nat.odd_iff.mp hlo; have := Nat.odd_iff.mp hro; omega
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero l := ⟨hl.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  have hab := cp i j hp hq hpq
  have hac := cp i k hp hl (hpq.trans hql)
  have had := cp i m hp hr ((hpq.trans hql).trans hlr)
  have hbc := cp j k hq hl hql
  have hbd := cp j m hq hr (hql.trans hlr)
  have hcd := cp k m hl hr hlr
  have hprod : p*q*l*r ≤ n := by
    have hh {x : ℕ} (e : ℕ) (h : x.Prime) : x ≤ x^e*x :=
      Nat.le_mul_of_pos_left _ (pow_pos h.pos _)
    rw [he]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hh i hp) (hh j hq)) (hh k hl)) (hh m hr)
  have hep : n = B*C*D*A := he.trans (by unfold A B C D; ring)
  have heq : n = A*C*D*B := he.trans (by unfold A B C D; ring)
  have hel : n = A*B*D*C := he.trans (by unfold A B C D; ring)
  let t := ((p:ℝ)-1)/(2*p)
  have ht : t ≤ 1/2 := by
    unfold t
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨S,T,U,Y,a,b,hS,hU,hdis,hφ⟩ := h
  have hT := hS.real_density hpo hp.one_lt hpn
  have hY := hU.real_density hpo hp.one_lt hpn
  have h₁ := axis_cost hp ho hep ((hab.symm.mul_left hac.symm).mul_left had.symm)
    hS hU hdis ht hT hY
  have h₂ := axis_cost hq ho heq ((hab.mul_left hbc.symm).mul_left hbd.symm)
    hS hU hdis ht hT hY
  have h₃ := axis_cost hl ho hel ((hac.mul_left hbc).mul_left hcd.symm)
    hS hU hdis ht hT hY
  have h₄ := axis_cost hr ho he ((had.mul_left hbd).mul_left hcd)
    hS hU hdis ht hT hY
  have h₅ := anova he hab hac had hbc hbd hcd T
  have h₆ := anova he hab hac had hbc hbd hcd Y
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have h₇ := total_cost hn' ht hT
  have h₈ := total_cost hn' ht hY
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hq1 : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have hl1 : (1:ℝ) < l := by exact_mod_cast hl.one_lt
  have hr1 : (1:ℝ) < r := by exact_mod_cast hr.one_lt
  have low := four_bound hp5 hq7 hl9 hr11 hprod hl
  dsimp only at low h₁ h₂ h₃ h₄ h₅ h₆
  rw [ratio_quad hp hq hl hr hpq hql hlr he] at low
  have hφ' : (n.totient:ℝ) ≤ 4*((a:ℝ)+b) := by exact_mod_cast hφ
  have cmp := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (show (n.totient:ℝ)/2 - 1 ≤ 2*((a:ℝ)+b) - 1 by linarith only [hφ'])
      (show 0 ≤ 2*p/(p-1:ℝ)+2*q/(q-1:ℝ)+2*l/(l-1:ℝ)+2*r/(r-1:ℝ) by positivity))
    (show 0 ≤ 2-t by linarith)
  unfold t at *
  linarith only [low,cmp,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

end A36.Flags
