module

public import LeanPlayground.A36.Cubic.Diagonal
public import LeanPlayground.A36.Moment.Tails
import LeanPlayground.A36.Cubic.Lower
import LeanPlayground.A36.Cubic.Upper
import LeanPlayground.A36.Cubic.Median
import LeanPlayground.A36.Moment.Large
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Incompatibility of the cubic moment bounds with the two strict tails

Choose a median among the sample values. The lower and upper cubic
estimates force the absolute deviation about this median to exceed
0.76158. This gives the primitive energy needed to bound both tails.
-/

@[expose] public section

namespace A36.Cubic

open Finset ThreePrime

/-- Choose the least sample value whose lower closed tail contains at
least half the sample. Both strict tails then have size at most half. -/
theorem exists_median {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) :
    ∃ m : ℝ, 2*#{i | m < x i} ≤ Fintype.card ι ∧ 2*#{i | x i < m} ≤ Fintype.card ι := by
  let A := univ.filter fun i => Fintype.card ι ≤ 2*#{j | x j ≤ x i}
  have hA : A.Nonempty := by
    obtain ⟨i, hi, htop⟩ := univ.exists_max_image x univ_nonempty
    refine ⟨i, mem_filter.mpr ⟨hi, ?_⟩⟩
    rw [filter_true_of_mem htop, card_univ]
    omega
  obtain ⟨i, hi, hmin⟩ := A.exists_min_image x hA
  refine ⟨x i, ?_, ?_⟩
  · have h := (mem_filter.mp hi).2
    have hc := card_filter_add_card_filter_not (s := univ) (fun j => x j ≤ x i)
    simp only [not_le, card_univ] at hc
    omega
  · let L := univ.filter fun j => x j < x i
    by_cases hL : L.Nonempty
    · obtain ⟨j, hj, hmax⟩ := L.exists_max_image x hL
      have hs : L ⊆ univ.filter fun k => x k ≤ x j :=
        fun k hk => mem_filter.mpr ⟨mem_univ _, hmax k hk⟩
      have h : ¬ Fintype.card ι ≤ 2*#{k | x k ≤ x j} := fun h =>
        (mem_filter.mp hj).2.not_ge (hmin j (mem_filter.mpr ⟨mem_univ _, h⟩))
      exact (Nat.mul_le_mul_left 2 (card_le_card hs)).trans (not_le.mp h).le
    · change 2*L.card ≤ _
      simp [not_nonempty_iff_eq_empty.mp hL]

private theorem numeric {N R B h : ℝ} (hn : 6500000000000000 ≤ N)
    (hr : 1800000000000000 ≤ 4*R) (hB : B/N ≤ 13/10^13) (hh : 0 < h)
    (hm : 2*(h+1/h) ≤ 4*((305/224+7/(4*Real.sqrt N)+2/R)*h+Real.sqrt (8*B/N)) +
      1/1000000) : 76158/100000 ≤ h := by
  have hs : (80000000 : ℝ) ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith)
  have h₁ : 7/(4*Real.sqrt N) ≤ 1/100000 := by
    rw [div_le_iff₀ (by linarith : 0 < 4*Real.sqrt N)]
    linarith
  have h₂ : 2/R ≤ 1/100000 := by
    rw [div_le_iff₀ (by linarith : 0 < R)]
    linarith
  have h₃ : Real.sqrt (8*B/N) ≤ 1/100000 := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_div_assoc]
    exact ⟨by norm_num, by linarith⟩
  by_contra! hlt
  have hinv := one_div_le_one_div_of_le hh hlt.le
  linarith only [hm, hlt, hinv, h₃, mul_le_mul_of_nonneg_right h₁ hh.le,
    mul_le_mul_of_nonneg_right h₂ hh.le]

/-- For orders with at least thirteen distinct prime divisors, the cubic
moment inequality rules out the prescribed height, projection and flags. -/
theorem contradiction {n r : ℕ} [NeZero n] (hn : 1 < n) (ho : Odd n)
    (hk : 13 ≤ n.primeFactors.card) (hmirror : Moment.MirrorBound n)
    (hr : n.totient ≤ 4*r) (x : ZMod n → ℝ)
    (hx : ∑ i, x i = 0) (hx₂ : ∑ i, x i^2 = (n : ℝ)) (he : ∀ i, x (-i) = x i)
    (hu : ∀ k, ¬IsUnit k → transform (fun i => (x i : ℂ)) k = 0)
    (hf : Prefix x ∧ Prefix (fun i => -x i))
    (a : Fin r → EuclideanSpace ℂ (ZMod n)) (ha : Orthonormal ℂ a)
    (hunit : ∀ l k, ¬IsUnit k → transform (a l) k = 0)
    (hl : ∀ i j, x i = x j → ∀ l, a l i = a l j)
    (h₃ : (∑ i, ∑ j, |x i-x j|^3)/(n : ℝ)^2 ≤ 2/((r : ℝ)*n) *
      (∑ i, ∑ j, |x i-x j| * (projection a i i+projection a j j-2*projection a i j)) +
        1/1000000) : False := by
  have hb := Moment.large_bounds ho hk
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have hφ : (0 : ℝ) < n.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  have hr' : (n.totient : ℝ) ≤ 4*r := by exact_mod_cast hr
  have hr₀ : (0 : ℝ) < r := by linarith
  obtain ⟨m, hm₁, hm₂⟩ := exists_median x
  rw [ZMod.card] at hm₁ hm₂
  let h := (∑ i, |x i-m|)/(n : ℝ)
  have hh : ∑ i, |x i-m| = (n : ℝ)*h := (mul_div_cancel₀ _ hn₀.ne').symm
  obtain ⟨hm, hpos, h1, _⟩ := median (ZMod.card n) (NeZero.pos _) x hx hx₂ hh hm₁ hm₂
  have hlo := lower x m h hx (by rwa [ZMod.card]) (by rwa [ZMod.card]) hm hpos h1
  rw [ZMod.card] at hlo
  obtain ⟨hsym,hzero,htr,hcap,d,hd,hd₂,hpref⟩ := diagonal hn ho hr x he hf a ha hunit hl m
  have hup := upper (ZMod.card n) (NeZero.pos _) x hx hx₂ hh hm₁ hm₂ hr₀
    (projection a) hsym hzero htr hcap d hd hd₂ hpref h₃
  have hmin := numeric (by exact_mod_cast hb.1) (by exact_mod_cast hb.2.1.trans hr)
    hb.2.2.2 hpos (hlo.trans hup)
  refine Moment.tails ho hmirror x hx hx₂ he hu hf m hm₁ hm₂
    ((mul_le_mul_of_nonneg_left hmin hn₀.le).trans_eq hh.symm) ?_ hb
  apply le_of_mul_le_mul_left _ hφ
  have hglobal := projection_layers ho x he a ha hunit hl
  linarith only [hglobal, mul_le_mul_of_nonneg_left hr' hn₀.le]

end A36.Cubic
