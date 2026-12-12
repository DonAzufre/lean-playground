module

public import LeanPlayground.E17.MergeBits
public import LeanPlayground.E17.EntropyEstimate

/-!
# Conditional entropy of bit strings

For a joint law q, the entropy of a bit conditioned on all other bits
is computed on pairs of strings differing only at that bit. The sum of
these conditional entropies is at most the joint entropy. The proof
marginalises the first bit and uses the two-term log-sum inequality.
-/

@[expose] public noncomputable section
namespace E17.Merge

open Real

variable {n : ℕ}

/-- Shannon entropy in bits. Vanishing masses contribute zero. -/
def entropy (q : Bits n → ℝ) : ℝ :=
  (∑ x, -(q x) * log (q x)) / log 2

private def term (a b : ℝ) := a * (log (a+b) - log a)

private theorem tangent {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) :
    term a b ≤ -a * log t + (a+b)*t - a := by
  rcases ha.eq_or_lt with h|h
  · subst a
    simpa [term] using mul_nonneg hb ht.le
  have he := Real.log_le_sub_one_of_pos (show 0 < (a+b)*t/a by positivity)
  rw [log_div (by positivity) h.ne', log_mul (by positivity) ht.ne'] at he
  have hh := mul_le_mul_of_nonneg_left he h.le
  rw [mul_sub a _ 1, mul_div_cancel₀ _ h.ne'] at hh
  unfold term
  linarith only [hh]

private theorem combine {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    term a b + term c d ≤ term (a+c) (b+d) := by
  rcases (add_nonneg ha hc).eq_or_lt with h|h
  · have := (add_eq_zero_iff_of_nonneg ha hc).mp h.symm
    simp [term, this.1, this.2]
  have h' : 0 < a+c+(b+d) := by positivity
  let t := (a+c)/(a+c+(b+d))
  have ht : 0 < t := div_pos h h'
  have hs : (a+b)*t + (c+d)*t = a+c := by
    rw [← add_mul, add_add_add_comm, mul_div_cancel₀ _ h'.ne']
  have he : term (a+c) (b+d) = -(a+c)*log t := by
    rw [term, show log t = _ from log_div h.ne' h'.ne']
    ring
  rw [he]
  linarith only [tangent ha hb ht, tangent hc hd ht, hs]

private def cons (b : Bool) (x : Bits n) : Bits (n+1) := Fin.cons b x

private theorem flip_zero (b : Bool) (x : Bits n) :
    flip 0 (cons b x) = cons (!b) x := by
  simp only [flip, cons, Fin.cons_zero, Fin.update_cons_zero]

private theorem flip_succ (i : Fin n) (b : Bool) (x : Bits n) :
    flip i.succ (cons b x) = cons b (flip i x) := by
  simp only [flip, cons, Fin.cons_succ, Fin.cons_update]

private theorem sum_cons (f : Bits (n+1) → ℝ) :
    ∑ x, f x = ∑ y : Bits n, (f (cons true y) + f (cons false y)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f,
    Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
  rfl

private theorem term_bound (q : Bits n → ℝ) (hq : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1) :
    ∑ i, ∑ x, term (q x) (q (flip i x)) ≤ ∑ x, -(q x) * log (q x) := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique] at hs
    simp [hs]
  | succ n ih =>
    let p : Bits n → ℝ := fun x => q (cons true x) + q (cons false x)
    have hp := ih p (fun x => add_nonneg (hq _) (hq _)) ((sum_cons q).symm.trans hs)
    rw [Fin.sum_univ_succ]
    have hm : ∑ i : Fin n, ∑ x, term (q x) (q (flip i.succ x)) ≤
        ∑ i, ∑ x, term (p x) (p (flip i x)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sum_cons]
      simp only [flip_succ]
      exact Finset.sum_le_sum fun x _ => combine (hq _) (hq _) (hq _) (hq _)
    refine (add_le_add le_rfl (hm.trans hp)).trans_eq ?_
    rw [sum_cons, sum_cons (fun x => -(q x) * log (q x)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [flip_zero, Bool.not_true, Bool.not_false, term, p]
    rw [add_comm (q (cons false x)) (q (cons true x))]
    ring

/-- Each edge of the cube is visited once in each direction. -/
theorem sum_flip_pair (i : Fin n) (f : Bits n → ℝ) :
    ∑ x, (f x + f (flip i x)) = 2 * ∑ x, f x := by
  let e : Bits n ≃ Bits n := ⟨flip i, flip i, flip_flip i, flip_flip i⟩
  rw [Finset.sum_add_distrib, two_mul, show ∑ x, f (flip i x) = ∑ x, f x from e.sum_comp f]

private theorem scale_log {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -a * log (a / (a+b)) = term a b := by
  rcases ha.eq_or_lt with h|h
  · simp [← h, term]
  rw [term, log_div h.ne' (by positivity)]
  ring

private theorem weighted_cost {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b) * Estimate.mergeCost 3 (a/(a+b)) = (term a b + term b a) / log 2 := by
  by_cases h : a+b = 0
  · have hz := (add_eq_zero_iff_of_nonneg ha hb).mp h
    simp [hz.1, hz.2, term]
  have he : 1 - a/(a+b) = b/(b+a) := by rw [add_comm b a]; field_simp; ring
  unfold Estimate.mergeCost
  rw [he, Nat.cast_ofNat, show (3:ℝ)-2 = 1 by norm_num, one_div, log_inv, ← mul_div_assoc,
    mul_sub, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ h,
    add_comm b a, mul_div_cancel₀ _ h, ← scale_log ha hb, ← scale_log hb ha, add_comm b a]
  ring

private theorem cost_pair {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Estimate.mergeCost 3 (a/(a+b)) + b * Estimate.mergeCost 3 (b/(b+a)) =
      (term a b + term b a) / log 2 := by
  by_cases h : a+b = 0
  · have hz := (add_eq_zero_iff_of_nonneg ha hb).mp h
    simp [hz.1, hz.2, term]
  have he : Estimate.mergeCost 3 (a/(a+b)) = Estimate.mergeCost 3 (b/(b+a)) := by
    apply mul_left_cancel₀ h
    rw [weighted_cost ha hb, add_comm a b, weighted_cost hb ha, add_comm (term b a)]
  rw [← he, ← add_mul, weighted_cost ha hb]

/-- The conditional entropy of each bit is computed using all the other
bits as side information. The logarithms in both quantities have base 2. -/
theorem entropy_chain (q : Bits n → ℝ) (hq : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1) :
    ∑ i, ∑ x, q x * Estimate.mergeCost 3 (q x / (q x + q (flip i x))) ≤ entropy q := by
  refine le_trans ?_ (div_le_div_of_nonneg_right (term_bound q hq hs)
    (log_pos (by norm_num : (1:ℝ) < 2)).le)
  simp only [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← sum_flip_pair i, ← sum_flip_pair i]
  refine Finset.sum_le_sum fun x _ => ?_
  simp only [flip_flip]
  exact le_of_eq (by simpa only [div_eq_mul_inv, add_mul] using cost_pair (hq x) (hq (flip i x)))

end E17.Merge
