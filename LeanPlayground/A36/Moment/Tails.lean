module

public import LeanPlayground.A36.Moment.Bound
public import LeanPlayground.A36.Moment.Primitive
public import LeanPlayground.A36.Cubic.Flags
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting the two strict tails of a height function

A lower bound for absolute deviation from the median gives primitive
energy on both strict tails. Apply the averaged dimension bound with
parameter 8/7 to each tail, then add at most one level for the median.
The resulting number of levels contradicts the global projection bound.
-/

@[expose] public section

namespace A36.Moment

open Finset ThreePrime Cubic

variable {n : ℕ} [NeZero n]

/-- The strict upper tail has average at least the mean absolute deviation.
The statement after clearing the tail size also covers an empty tail. -/
private theorem tail_mass (x : ZMod n → ℝ) (hx : ∑ i, x i = 0) (m : ℝ)
    (hh : (n : ℝ)*(76158/100000) ≤ ∑ i, |x i-m|) {a : ℝ}
    (ha : ((#{i | m < x i}) : ℝ) = a*n) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1/2) :
    (58/100)*a^2*(n : ℝ)^2 ≤ (∑ i with m < x i, x i)^2 := by
  have he (i) : |x i-m| = (if m < x i then 2*(x i-m) else 0) + (m-x i) := by
    split
    · rw [abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_nonpos (by linarith)]
      ring
  have hd : ∑ i, |x i-m| = 2*((∑ i with m < x i, x i) - a*n*m) + n*m := by
    simp_rw [he]
    rw [sum_add_distrib, ← sum_filter, ← mul_sum, sum_sub_distrib, sum_sub_distrib,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ha, card_univ, ZMod.card, hx, sub_zero]
  have hgap : 0 ≤ (∑ i, |x i-m|) - n*m := by
    rw [hd, ← ha]
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    have h := sum_nonneg (s := univ.filter fun i => m < x i)
      (fun i hi => sub_nonneg.mpr (mem_filter.mp hi).2.le)
    linarith
  have hmass : 76158/100000*a*n ≤ ∑ i with m < x i, x i := by
    linarith only [hd, mul_nonneg (show 0 ≤ 1-2*a by linarith) hgap,
      mul_le_mul_of_nonneg_left hh ha₀]
  have hnum : (58/100 : ℝ) ≤ (76158/100000 : ℝ)^2 := by norm_num
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hmass 2)
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnum (sq_nonneg _)) (sq_nonneg _)

/-- The quartic dimension bound attains its maximum at the half-size cut.
The remaining two terms allow for the reflection errors. -/
private theorem tail_arithmetic {N a D : ℝ} (hn : 6500000000000000 ≤ N)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hD : D ≤ 266/1000000) :
    (8/7-1)^2*a+(8/7)*(2-8/7)*a^2-(8/7)^2*a*(1-a)*(7/8*(58/100)*a^2)
      + a/Real.sqrt N + (8/7)^2*D ≤ 2141/10000 := by
  have hs : (80000000 : ℝ) ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith)
  have he : a/Real.sqrt N ≤ (1/2)/80000000 :=
    div_le_div₀ (by norm_num) ha' (by norm_num) hs
  have hq : 0 ≤ (1-2*a)*(1624*a^3+812*a*(1/2-a)+1588*a+1047) := by
    have : 0 ≤ 1-2*a := by linarith
    have : 0 ≤ 1/2-a := sub_nonneg.mpr ha'
    positivity
  linarith only [hq, he, hD]

/-- Bound the number of distinct heights strictly above the chosen median. -/
theorem tail_count (ho : Odd n) (hmirror : MirrorBound n) (x : ZMod n → ℝ)
    (hx : ∑ i, x i = 0) (hx₂ : ∑ i, x i^2 = (n : ℝ)) (he : ∀ i, x (-i) = x i)
    (hu : ∀ k, ¬IsUnit k → transform (fun i => (x i : ℂ)) k = 0)
    (hf : Prefix x) (m : ℝ) (hm : 2*#{i | m < x i} ≤ n)
    (hh : (n : ℝ)*(76158/100000) ≤ ∑ i, |x i-m|)
    (hn : 6500000000000000 ≤ n)
    (hD : (∏ p ∈ n.primeFactors, Mirror.factor p)/16 ≤ (266/1000000 : ℝ)) :
    2*(#((univ.filter fun i => m < x i).image x) : ℝ)/n ≤ 2141/10000 := by
  let S := univ.filter fun i => m < x i
  let a := (S.card : ℝ)/n
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have ha : (S.card : ℝ) = a*n := (div_mul_cancel₀ _ hn₀.ne').symm
  have ha₀ : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hn₀.le
  have ha₁ : a ≤ 1/2 := by
    have h : 2*(S.card : ℝ) ≤ n := by exact_mod_cast hm
    rw [ha] at h
    apply le_of_mul_le_mul_right _ hn₀
    linarith
  have hs : ∀ i, -i ∈ S ↔ i ∈ S := by simp [S, he]
  obtain ⟨T, hst, ht, f, hf, he', hs', ht'⟩ := hf m
  have hm' := tail_mass x hx m hh ha ha₀ ha₁
  have hc := primitive_capture S x hu hx₂
  have hmain := primitive_energy (a := a) (t := 7/8*(58/100)*a^2) ho S T hst ha
    (by rw [mul_assoc (7/8 : ℝ)]; linarith only [hm', hc])
  have hb := bound (b := 8/7) ho S T hs ht hst ha (by norm_num) (by norm_num)
    f hf he' hs' ht' hmain hmirror
  rw [Fintype.card_coe] at hb
  exact hb.trans (tail_arithmetic (by exact_mod_cast hn) ha₀ ha₁ hD)

private theorem levels (x : ZMod n → ℝ) (m : ℝ) :
    #(univ.image x) ≤ #((univ.filter fun i => m < x i).image x) +
      #((univ.filter fun i => -m < -x i).image (fun i => -x i)) + 1 := by
  let S := univ.filter fun i => m < x i
  let T := univ.filter fun i => x i < m
  have hsub : univ.image x ⊆ insert m (S.image x ∪ T.image x) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    rcases lt_trichotomy (x i) m with h | h | h
    · exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem x (mem_filter.mpr ⟨hi, h⟩)))
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert_of_mem (mem_union_left _ (mem_image_of_mem x (mem_filter.mpr ⟨hi, h⟩)))
  have hcard : #(T.image fun i => -x i) = #(T.image x) := by
    rw [← card_image_of_injective (T.image x) neg_injective, image_image]
    rfl
  simp only [neg_lt_neg_iff]
  change _ ≤ #(S.image x) + #(T.image fun i => -x i) + 1
  rw [hcard]
  exact (card_le_card hsub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

/-- The two strict tails together with the possible median level cannot
supply the number of levels required by the projection estimate. -/
theorem tails (ho : Odd n) (hmirror : MirrorBound n) (x : ZMod n → ℝ)
    (hx : ∑ i, x i = 0) (hx₂ : ∑ i, x i^2 = (n : ℝ)) (he : ∀ i, x (-i) = x i)
    (hu : ∀ k, ¬IsUnit k → transform (fun i => (x i : ℂ)) k = 0)
    (hf : Prefix x ∧ Prefix (fun i => -x i))
    (m : ℝ) (hm₁ : 2*#{i | m < x i} ≤ n) (hm₂ : 2*#{i | x i < m} ≤ n)
    (hh : (n : ℝ)*(76158/100000) ≤ ∑ i, |x i-m|)
    (hl : (n : ℝ)/4 ≤ 7/8*(#(univ.image x) : ℝ) + (n : ℝ)/16 +
      4*(2 : ℝ)^n.primeFactors.card)
    (hb : 6500000000000000 ≤ n ∧ 1800000000000000 ≤ n.totient ∧
      (∏ p ∈ n.primeFactors, Mirror.factor p)/16 ≤ (266/1000000 : ℝ) ∧
      (2 : ℝ)^n.primeFactors.card / n ≤ 13/10^13) : False := by
  obtain ⟨hn, _, hD, hB⟩ := hb
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have h₁ := tail_count ho hmirror x hx hx₂ he hu hf.1 m hm₁ hh hn hD
  have h₂ := tail_count ho hmirror (fun i => -x i)
    (by simp [hx]) (by simp [hx₂]) (by simp [he])
    (by
      intro k hk
      simpa [transform, neg_mul] using congrArg Neg.neg (hu k hk))
    hf.2 (-m) (by simpa only [neg_lt_neg_iff] using hm₂)
    (by simpa only [neg_sub_neg, abs_sub_comm m] using hh) hn hD
  rw [div_le_iff₀ hn₀] at h₁ h₂ hB
  have hlevel : (#(univ.image x) : ℝ) ≤ (#((univ.filter fun i => m < x i).image x) : ℝ) +
      (#((univ.filter fun i => -m < -x i).image (fun i => -x i)) : ℝ) + 1 :=
    by exact_mod_cast levels x m
  have hn' : (6500000000000000 : ℝ) ≤ n := by exact_mod_cast hn
  linarith only [h₁, h₂, hl, hB, hlevel, hn']

end A36.Moment
