module

public import LeanPlayground.A36.Rows.Threshold
public import LeanPlayground.A36.Rows.Totient
public import LeanPlayground.A36.Flags.FiveShape
public import LeanPlayground.A36.Flags.MultipleThree

/-! # Five distinct prime factors, with arbitrary exponents -/

@[expose] public section

namespace A36.Rows

open Finset Flags

variable {n : ℕ} [NeZero n]

private theorem at_five {m : ℕ} (ho : Odd n) (hn : n = m*5)
    (hm : 17017 ≤ m) (hφ : 9216*n ≤ 17017*n.totient) (h : Obstruction n) : False := by
  subst n
  have : NeZero m := ⟨by omega⟩
  obtain ⟨S,T,U,Y,a,b,hS,hU,_,he⟩ := h
  have h₁ := (row_data (r := 2) rfl (by decide) ho (by omega) hS).at_five hm
  have h₂ := (row_data (r := 2) rfl (by decide) ho (by omega) hU).at_five hm
  omega

private theorem at_seven {m : ℕ} (ho : Odd n) (hn : n = m*7)
    (hm : 46189 ≤ m) (hφ : 207360*n ≤ 323323*n.totient) (h : Obstruction n) : False := by
  subst n
  have : NeZero m := ⟨by omega⟩
  obtain ⟨S,T,U,Y,a,b,hS,hU,_,he⟩ := h
  have h₁ := (row_data (r := 3) rfl (by decide) ho (by omega) hS).at_seven (by omega)
  have h₂ := (row_data (r := 3) rfl (by decide) ho (by omega) hU).at_seven (by omega)
  omega

/-- For any sufficiently large complementary order, a single prime
divisor yields a necessary totient inequality. -/
theorem row_obstruction {m p r : ℕ} (ho : Odd n) (hn : n = m*p)
    (hp : p.Prime) (hr : 3 ≤ r) (he : p = 2*r+1)
    (hm : 40000 ≤ m) (h : Obstruction n) : 250*n.totient < 385*r*m := by
  subst n
  have : NeZero m := ⟨by omega⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨S,T,U,Y,a,b,hS,hU,_,hab⟩ := h
  have h₁ := (row_data he hp ho (by omega) hS).at_large hr he hm
  have h₂ := (row_data he hp ho (by omega) hU).at_large hr he hm
  omega

/-- Exclude all odd orders with five distinct primes. -/
theorem no_five (hn : 5 ≤ n) (ho : Odd n) (hc : n.primeFactors.card = 5)
    (h : Obstruction n) : False := by
  have hp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hd := Nat.minFac_dvd n
  have hop := ho.of_dvd_nat hd
  have hpo := Nat.odd_iff.mp hop
  have he := (Nat.div_mul_cancel hd).symm
  by_cases h3 : n.minFac = 3
  · have hl := shape_five hn ho hc.ge
    exact (five_ratio hn ho hc).not_gt ((multiple_three ho (by omega) (h3 ▸ hd) h).2 hl)
  have h5 : 5 ≤ n.minFac := by have := hp.two_le; omega
  by_cases h₅ : n.minFac = 5
  · obtain ⟨hm,hφ⟩ := five_5 hc h5
    exact at_five ho (by rw [← h₅]; exact he) hm hφ h
  have h7 : 7 ≤ n.minFac := by omega
  by_cases h' : n.minFac = 7
  · obtain ⟨hm,hφ⟩ := five_7 hc h7
    exact at_seven ho (by rw [← h']; exact he) hm hφ h
  have hn9 : n.minFac ≠ 9 := fun e => (by decide : ¬Nat.Prime 9) (e ▸ hp)
  have h11 : 11 ≤ n.minFac := by omega
  obtain ⟨r,hr⟩ := hop
  obtain ⟨hm,hφ⟩ := five_11 hc h11
  have hx := row_obstruction ho he hp (show 3 ≤ r by omega) hr (by omega) h
  rw [mul_assoc] at hx
  conv_rhs at he => rhs; rw [hr]
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (n/n.minFac) 2, Nat.mul_comm (n/n.minFac) r] at he
  by_cases hs : n.minFac = 11
  · have hr5 : r = 5 := by omega
    rw [hr5] at hx he
    omega
  have h13 : 13 ≤ n.minFac := by omega
  by_cases ht : n.minFac = 13
  · have hr6 : r = 6 := by omega
    have hφ' := (five_13 hc h13).2
    rw [hr6] at hx he
    omega
  have hn15 : n.minFac ≠ 15 := fun e => (by decide : ¬Nat.Prime 15) (e ▸ hp)
  have hφ' := (five_17 hc (by omega)).2
  omega

end A36.Rows
