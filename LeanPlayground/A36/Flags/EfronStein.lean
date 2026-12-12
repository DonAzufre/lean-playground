module

public import LeanPlayground.A36.Flags.Second
public import LeanPlayground.A36.ThreePrime.Fourier
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Fin

/-!
# The Efron–Stein inequality on three coprime cyclic factors

Averaging over a fiber of length `k` keeps exactly the Fourier modes
divisible by `k`. Among three pairwise coprime factors of the group order,
only the constant mode survives all three averages.
-/

@[expose] public noncomputable section

namespace A36.Flags

open Finset ThreePrime
open scoped ComplexConjugate

variable {n k : ℕ} [NeZero n] [NeZero k]

private def ind (T : Finset (ZMod n)) (x : ZMod n) : ℂ :=
  if x ∈ T then 1 else 0

private def average (k : ℕ) [NeZero k] (T : Finset (ZMod n)) (x : ZMod n) : ℂ :=
  (∑ i : ZMod k, ind T (x + ↑(n/k) * ↑i.val)) / k

private theorem scaled_character (hk : k ∣ n) (j : ZMod n) (i : ZMod k) :
    character (j * ((↑(n/k) : ZMod n) * (i.val : ZMod n))) = character (i * (j.val : ZMod k)) := by
  have hd : n/k ≠ 0 := fun h => (NeZero.ne n)
    (by rw [← Nat.div_mul_cancel hk, h, zero_mul])
  have hc : (↑(n/k) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  have hn : (n : ℂ) = ↑(n/k) * (k : ℂ) := by exact_mod_cast (Nat.div_mul_cancel hk).symm
  have h : j * (↑(n/k) * ↑i.val) = ↑((n/k) * (i.val * j.val) : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_mul, ZMod.natCast_zmod_val, mul_comm j, mul_assoc]
  rw [h, character_natCast, Nat.cast_mul, hn, mul_left_comm _ (↑(n/k) : ℂ),
    mul_div_mul_left _ _ hc, ← character_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]

private theorem average_transform (hk : k ∣ n) (T : Finset (ZMod n)) (j : ZMod n) :
    transform (average k T) (-j) =
      if k ∣ j.val then conj (transform (ind T) j) else 0 := by
  have hc : transform (ind T) (-j) = conj (transform (ind T) j) := by
    simp [transform, ind, neg_mul, AddChar.map_neg_eq_conj]
  have hr (i : ZMod k) :
      ∑ x, ind T (x + ↑(n/k) * ↑i.val) * character (-j * x) =
        transform (ind T) (-j) * character (i * (j.val : ZMod k)) := by
    rw [← scaled_character hk j i, transform, sum_mul]
    refine Fintype.sum_equiv (Equiv.addRight ((↑(n/k) : ZMod n) * (i.val : ZMod n))) _ _ fun x => ?_
    rw [Equiv.coe_addRight, mul_assoc, ← AddChar.map_add_eq_mul, mul_add, neg_mul j,
      neg_mul j, neg_add_cancel_right]
  simp only [transform, average, div_mul_eq_mul_div, sum_mul]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_comm, ← div_eq_mul_inv]
  simp_rw [hr]
  rw [← mul_sum, sum_character, hc]
  simp only [ZMod.natCast_eq_zero_iff]
  split
  · exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne k))
  · simp

/-- Squared Fourier magnitude of the indicator of a set. -/
def energy (T : Finset (ZMod n)) (j : ZMod n) : ℝ :=
  ‖transform (fun x => if x ∈ T then 1 else 0) j‖ ^ 2

/-- Averaging over a cyclic subgroup retains the modes divisible by its order. -/
theorem second_fourier (hk : k ∣ n) (T : Finset (ZMod n)) :
    (n : ℝ) * second k T = ∑ j, if k ∣ j.val then energy T j else 0 := by
  have hn : ∑ x, ind T x * average k T x = (second k T : ℂ) := by
    simp only [ind, average, ite_mul, one_mul, zero_mul, ← sum_filter, filter_mem_eq_inter,
      univ_inter, sum_const, nsmul_eq_mul, mul_one, second, Complex.ofReal_sum,
      Complex.ofReal_div, Complex.ofReal_natCast]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, ← hn, ← transform_pairing, Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [average_transform hk]
  split
  · rw [energy, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
    rfl
  · simp

theorem total_energy (T : Finset (ZMod n)) :
    ∑ j, energy T j = (n : ℝ) * T.card := by
  have h : second 1 T = T.card := by
    unfold second
    calc
      _ = ∑ _ ∈ T, (1 : ℝ) := sum_congr rfl fun x hx => by simp [hx]
      _ = _ := by simp
  simpa [h] using (second_fourier (one_dvd n) T).symm

theorem zero_energy (T : Finset (ZMod n)) : energy T 0 = (T.card : ℝ)^2 := by
  simp [energy, transform]

/-- Finite cyclic Efron–Stein inequality, in the form of a sum of
conditional variances. The lengths can overlap provided that their
least common multiple is the order of the group. -/
theorem second_bound {ι : Type} [Fintype ι] (d : ι → ℕ) [∀ i, NeZero (d i)]
    (hd : ∀ i, d i ∣ n) (hcover : ∀ j : ℕ, (∀ i, d i ∣ j) → n ∣ j)
    (T : Finset (ZMod n)) :
    (T.card : ℝ) - (T.card : ℝ)^2 / n ≤ ∑ i, ((T.card : ℝ) - second (d i) T) := by
  classical
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have hz : energy T 0 = ∑ j, if j = 0 then energy T j else 0 := by simp
  apply le_of_mul_le_mul_left _ hp
  rw [mul_sub, mul_div_cancel₀ _ hp.ne', ← total_energy, ← zero_energy, hz,
    ← sum_sub_distrib, mul_sum]
  simp_rw [mul_sub, ← total_energy, second_fourier (hd _), ← sum_sub_distrib]
  rw [sum_comm (γ := ι)]
  refine sum_le_sum fun j _ => ?_
  have he : 0 ≤ energy T j := sq_nonneg _
  have hn' (i : ι) : 0 ≤ energy T j - (if d i ∣ j.val then energy T j else 0) := by
    split <;> simp [he]
  by_cases h : j = 0
  · rw [ite_eq_left h, sub_self]
    exact sum_nonneg fun i _ => hn' i
  · have hv : ¬∀ i, d i ∣ j.val := fun he' => h ((ZMod.val_eq_zero j).mp
      (Nat.eq_zero_of_dvd_of_lt (hcover j.val he') j.val_lt))
    obtain ⟨i, hi⟩ := not_forall.mp hv
    refine le_trans ?_ (single_le_sum (fun a _ => hn' a) (mem_univ i))
    rw [ite_eq_right hi, ite_eq_right h]

/-- The sum of the three fiber second moments is at most twice the
support size plus the contribution of the constant Fourier mode. -/
theorem efron_stein {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    (hn : n = a*b*c) (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (T : Finset (ZMod n)) :
    second a T + second b T + second c T ≤ 2 * (T.card : ℝ) + (T.card : ℝ)^2 / n := by
  have ha : a ∣ n := hn ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hb : b ∣ n := hn ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hc : c ∣ n := hn ▸ dvd_mul_left _ _
  let d : Fin 3 → ℕ := fun i => if i = 0 then a else if i = 1 then b else c
  let : ∀ i, NeZero (d i) := fun i => by unfold d; split_ifs <;> infer_instance
  have hd (i : Fin 3) : d i ∣ n := by unfold d; split_ifs <;> assumption
  have hcover (j : ℕ) (h : ∀ i, d i ∣ j) : n ∣ j := by
    rw [hn]
    exact (hac.mul_left hbc).mul_dvd_of_dvd_of_dvd
      (hab.mul_dvd_of_dvd_of_dvd (h 0) (h 1)) (h 2)
  have h := second_bound d hd hcover T
  rw [Fin.sum_univ_three] at h
  change _ ≤ ((T.card : ℝ) - second a T) + (_ - second b T) + (_ - second c T) at h
  linarith

end A36.Flags
