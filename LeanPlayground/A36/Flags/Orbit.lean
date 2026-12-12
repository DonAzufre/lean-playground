module

public import LeanPlayground.A36.Flags.Extremes
public import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A half-density bound on unit orbits

Write a nonzero step as a unit times a divisor `g` and factor its
additive order as `d*p` with `p` prime. At least `p-1` of the multipliers
`1+d*j` lift to units. Their translates form part of an order-`p` line.
Averaging over all units converts the line bound into the orbit bound.
-/

@[expose] public section

namespace A36.Flags

open Finset

variable {n p : ℕ} [NeZero n]

omit [NeZero n] in
private theorem stride_congr {a b d m : ℕ} (hn : d*m = n)
    (h : (a : ZMod m) = (b : ZMod m)) : (d : ZMod n) * a = (d : ZMod n) * b := by
  have he := ((ZMod.natCast_eq_natCast_iff a b m).mp h).mul_left' d
  rw [hn] at he
  rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
  exact he

private theorem lift_step [NeZero p] {g d : ℕ} (hp : Nat.Prime p) (hn : g*(d*p) = n)
    (j : ZMod p) (hj : 1 + (d : ZMod p) * j ≠ 0) :
    ∃ w : (ZMod n)ˣ, (g : ZMod n) * w.val = (g : ZMod n) + ↑(g*d) * (j.val : ZMod n) := by
  have hcop : (1 + d*j.val).Coprime (d*p) := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_add_mul_left_left]
    refine ⟨Nat.coprime_one_left _, ?_⟩
    rw [Nat.coprime_comm,
      hp.coprime_iff_not_dvd]
    rwa [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      ZMod.natCast_zmod_val]
  have hd : d*p ∣ n := ⟨g, hn.symm.trans (Nat.mul_comm _ _)⟩
  let v := ZMod.unitOfCoprime _ hcop
  obtain ⟨w, hw⟩ := ZMod.unitsMap_surjective hd v
  have he : (w.val.val : ZMod (d*p)) = ↑(1 + d*j.val : ℕ) := by
    rw [ZMod.natCast_val, ← ZMod.unitsMap_val hd, hw]
    rfl
  refine ⟨w, ?_⟩
  have h := stride_congr hn he
  rw [ZMod.natCast_zmod_val, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at h
  rw [h, Nat.cast_mul, mul_add, mul_one, mul_assoc]

private theorem good_count [NeZero p] (hp : Nat.Prime p) (d : ℕ) :
    p - 1 ≤ #{j : ZMod p | 1 + (d : ZMod p) * j ≠ 0} := by
  let : Fact p.Prime := ⟨hp⟩
  have h : #{j : ZMod p | ¬ (1 + (d : ZMod p) * j ≠ 0)} ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    have hi' : 1 + (d : ZMod p) * i = 0 := not_not.mp (mem_filter.mp hi).2
    have hj' : 1 + (d : ZMod p) * j = 0 := not_not.mp (mem_filter.mp hj).2
    have hd : (d : ZMod p) ≠ 0 := by intro hd; simp [hd] at hi'
    exact mul_left_cancel₀ hd (add_left_cancel (hi'.trans hj'.symm))
  have hs := card_filter_add_card_filter_not (s := univ)
    (fun j : ZMod p => 1 + (d : ZMod p) * j ≠ 0)
  rw [card_univ, ZMod.card] at hs
  omega

private theorem average_units {ι : Type} [Fintype ι] (hι : 0 < Fintype.card ι)
    (w : ι → (ZMod n)ˣ) (P : (ZMod n)ˣ → Prop) [DecidablePred P]
    (h : ∀ u : (ZMod n)ˣ, 2 * #{j : ι | P (u * w j)} ≤ Fintype.card ι) :
    2 * #{u : (ZMod n)ˣ | P u} ≤ n.totient := by
  have H := sum_le_sum (s := univ) fun u _ => h u
  have he (j) : (∑ u, if P (u * w j) then 1 else 0) = #{u | P u} := by
    rw [card_filter]
    exact Fintype.sum_equiv (Equiv.mulRight (w j)) _ _ fun _ => rfl
  simp only [card_filter, ← mul_sum] at H
  rw [sum_comm] at H
  simp only [he, sum_const, card_univ, ZMod.card_units_eq_totient, smul_eq_mul] at H
  rw [mul_comm (Fintype.card ι), ← mul_assoc] at H
  exact Nat.le_of_mul_le_mul_right H hι

private theorem stride_action [NeZero p] {g d : ℕ} (hn : g*d*p = n)
    (u : (ZMod n)ˣ) (j : ZMod p) :
    (↑(g*d) : ZMod n) * (((u.val.val : ZMod p) * j).val : ZMod n) =
      u.val * (↑(g*d) * (j.val : ZMod n)) := by
  have h : (((u.val.val : ZMod p) * j).val : ZMod p) = ↑(u.val.val*j.val : ℕ) := by
    rw [ZMod.natCast_zmod_val, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [stride_congr hn h, Nat.cast_mul u.val.val, ZMod.natCast_zmod_val, mul_left_comm]

/-- A set containing at most half of every nontrivial cyclic subgroup
translate has density at most one half along each translated unit orbit. -/
theorem orbit_of_sparse (ho : Odd n) {S : Finset (ZMod n)}
    (hS : ∀ (p d : ℕ) [NeZero p], 1 < p → d * p = n → ∀ i : ZMod n,
      2 * #{j : ZMod p | i + (d : ZMod n) * (j.val : ZMod n) ∈ S} ≤ p)
    (x h : ZMod n) (hh : h ≠ 0) :
    2 * #{u : (ZMod n)ˣ | x + (u : ZMod n) * h ∈ S} ≤ n.totient := by
  obtain ⟨g, ⟨m, hm⟩, v, hv, he⟩ := ZMod.eq_unit_mul_divisor h
  have hm1 : m ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hm
    exact hh (by rw [he, ← hm, ZMod.natCast_self, mul_zero])
  obtain ⟨p, hp, ⟨d, hd⟩⟩ := Nat.exists_prime_and_dvd hm1
  let : NeZero p := ⟨hp.ne_zero⟩
  have hn : g*(d*p) = n := by rw [Nat.mul_comm d p, ← hd, ← hm]
  have hn' : g*d*p = n := (Nat.mul_assoc _ _ _).trans hn
  have hpo : Odd p := ho.of_dvd_nat ⟨g*d, hn'.symm.trans (Nat.mul_comm _ _)⟩
  let I := {j : ZMod p // 1 + (d : ZMod p) * j ≠ 0}
  have hI : p - 1 ≤ Fintype.card I := by
    rw [Fintype.card_subtype]
    exact good_count hp d
  choose w hw using fun j : I => lift_step hp hn j.val j.property
  have hp1 := hp.one_lt
  apply average_units (ι := I) (by omega) w (fun u => x + u.val * h ∈ S)
  intro u
  let a : (ZMod n)ˣ := u * hv.unit
  let J := fun j : I => (a.val.val : ZMod p) * j.val
  have hJ : Function.Injective J := by
    have hu : IsUnit (a.val.val : ZMod p) := by
      rw [ZMod.natCast_val]
      exact ZMod.isUnit_cast_of_dvd ⟨g*d, hn'.symm.trans (Nat.mul_comm _ _)⟩ a
    exact fun _ _ hxy => Subtype.ext (hu.mul_left_cancel hxy)
  have hE (j : I) : x + (u * w j).val * h =
      x + a.val * g + (↑(g*d) : ZMod n) * ((J j).val : ZMod n) := by
    unfold J
    rw [stride_action hn']
    rw [he, Units.val_mul]
    have ha : a.val = u.val * v := rfl
    rw [ha]
    linear_combination (u.val * v) * hw j
  have hs := hS p (g*d) hp1 hn' (x + a.val * g)
  have hle : #{j : I | x + (u * w j).val * h ∈ S} ≤
      #{j : ZMod p | x + a.val * g + (↑(g*d) : ZMod n) * (j.val : ZMod n) ∈ S} := by
    refine card_le_card_of_injOn J (fun j hj => mem_filter.mpr ⟨mem_univ _, ?_⟩) hJ.injOn
    rw [← hE]
    exact (mem_filter.mp hj).2
  have := Nat.odd_iff.mp hpo
  exact (Nat.mul_le_mul_left _ hle).trans (by omega)

/-- Orbit form of the sparsity bound for an extremal band. -/
theorem Band.orbit {S T : Finset (ZMod n)} {a : ℕ}
    (hS : Band S T a) (ho : Odd n) (x h : ZMod n) (hh : h ≠ 0) :
    2 * #{u : (ZMod n)ˣ | x + (u : ZMod n) * h ∈ S} ≤ n.totient :=
  orbit_of_sparse ho hS.sparse x h hh

end A36.Flags
