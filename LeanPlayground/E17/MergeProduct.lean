module

public import LeanPlayground.E17.MergeCeiling
public import LeanPlayground.E17.MergeMasks

/-!
# Sharpness of the binary steering bound

Every value of the scalar objective is realised by a real product signal
on every nonempty block. Together with the Walsh and entropy bounds this
identifies the supremum for the signal model, independently of block size.
-/

@[expose] public noncomputable section
namespace E17.Merge
open Real Matrix

variable {n : ℕ}

def productAmp (r : ℝ) (b : Bool) : ℝ :=
  (sqrt (1-r) - Weak.sgn b * sqrt r) / sqrt 2

def productSignal (r : ℝ) (x : Bits n) : ℝ := ∏ i, productAmp r (x i)

private theorem signal_sq (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (x : Bits n) :
    productSignal r x ^ 2 = maskProb (1/2 + sqrt (r*(1-r))) x := by
  rw [productSignal, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [productAmp, div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sqrt_mul hr]
  have h₁ := sq_sqrt (sub_nonneg.mpr hr')
  have h₂ := sq_sqrt hr
  cases x i <;> simp [Weak.sgn] <;> nlinarith only [h₁, h₂]

private theorem mask_marginal (p : ℝ) (i : Fin n) :
    (∑ x : Bits n, if x i then maskProb p x else 0) = p := by
  let f (j : Fin n) (b : Bool) : ℝ :=
    (if j = i then (if b then 1 else 0) else 1) * (if b then p else 1-p)
  have h (x : Bits n) : (∏ j, f j (x j)) = if x i then maskProb p x else 0 := by
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ,
      ↓reduceIte, maskProb]
    rw [ite_mul, one_mul, zero_mul]
  have hf (j : Fin n) : (∑ b : Bool, f j b) = if j = i then p else 1 := by
    by_cases hj : j = i <;> simp [f, hj]
  simp_rw [← h]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) f]
  simp only [hf, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem walsh_entry (r : ℝ) (b : Bool) :
    (∑ c : Bool, ((if b then Weak.sgn c else 1) / sqrt 2) * productAmp r c) =
      if b then -sqrt r else sqrt (1-r) := by
  rw [Fintype.sum_bool]
  simp only [productAmp, div_mul_div_comm, mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  cases b <;> simp [Weak.sgn] <;> ring

private theorem matrix_prod (w x : Bits n) :
    walshMatrix n w x = ∏ i, (if w i then Weak.sgn (x i) else 1) / sqrt 2 := by
  have hs : sqrt (Fintype.card (Bits n) : ℝ) = sqrt 2 ^ n := by
    rw [← sqrt_sq (pow_nonneg (sqrt_nonneg 2) n), ← pow_mul, Nat.mul_comm, pow_mul,
      sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    simp [Bits]
  simp only [walshMatrix, walshSign, Matrix.of_apply, Finset.prod_div_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, hs]

theorem product_spectrum (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) (w : Bits n) :
    spectrum (productSignal r) w = maskProb r w := by
  have hw : walsh (productSignal r) w = ∏ i, if w i then -sqrt r else sqrt (1-r) := by
    let f (i : Fin n) (c : Bool) := ((if w i then Weak.sgn c else 1) / sqrt 2) * productAmp r c
    change (∑ x : Bits n, walshMatrix n w x * productSignal r x) = _
    simp only [matrix_prod, productSignal, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ => Bool) f]
    exact Finset.prod_congr rfl fun i _ => walsh_entry r (w i)
  rw [spectrum, hw, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  split <;> simp [sq_sqrt hr, sq_sqrt (sub_nonneg.mpr hr')]

private theorem log_weight (a b : ℝ) :
    -(a*b) * log (a*b) = (-a * log a) * b + a * (-b * log b) := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [log_mul ha hb]
  ring

private theorem mask_entropy_raw (r : ℝ) (n : ℕ) :
    (∑ x : Bits n, -(maskProb r x) * log (maskProb r x)) =
      n * (-r * log r - (1-r) * log (1-r)) := by
  induction n with
  | zero => simp [maskProb]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp
      (fun x => -(maskProb r x) * log (maskProb r x)),
      Fintype.sum_prod_type, Fintype.sum_bool]
    have h (b : Bool) (x : Bits n) :
        maskProb r (Fin.consEquiv (fun _ : Fin (n+1) => Bool) (b,x)) =
        (if b then r else 1-r) * maskProb r x := by
      simp [maskProb, Fin.prod_univ_succ]
    simp only [h, Bool.false_eq_true, ↓reduceIte, log_weight, Finset.sum_add_distrib,
      ← Finset.mul_sum, maskProb_sum, ih, Nat.cast_succ]
    ring

theorem mask_entropy (r : ℝ) (n : ℕ) :
    entropy (maskProb r : Bits n → ℝ) = n * Estimate.mergeCost 3 r := by
  rw [entropy, mask_entropy_raw, Estimate.mergeCost]
  norm_num [one_div, log_inv]
  ring

theorem product_gain (n : ℕ) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ∃ F : Bits n → ℝ, energy F = 1 ∧ gross F - entropy (spectrum F) =
      (n:ℝ) * (1/2 + sqrt (r*(1-r)) - Estimate.mergeCost 3 r) := by
  refine ⟨productSignal r, ?_, ?_⟩
  · simp only [energy, signal_sq r hr hr', maskProb_sum]
  · have he : spectrum (productSignal r : Bits n → ℝ) = maskProb r :=
      funext (product_spectrum r hr hr')
    rw [he, mask_entropy]
    simp only [gross, signal_sq r hr hr', mask_marginal, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]

/-- Per-coordinate net values for arbitrary real block signals. -/
def steeringRates (n : ℕ) : Set ℝ :=
  {v | ∃ F : Bits n → ℝ, energy F = 1 ∧ (gross F - entropy (spectrum F)) / n = v}

/-- Values obtained by varying one scalar spectral mass. -/
def scalarRates : Set ℝ :=
  {v | ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ 1/2 + sqrt (r*(1-r)) - Estimate.mergeCost 3 r = v}

theorem scalarRates_bdd : BddAbove scalarRates := by
  refine ⟨1, ?_⟩
  rintro _ ⟨r, hr, hr', rfl⟩
  have hs : sqrt (r*(1-r)) ≤ 1/2 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by nlinarith [sq_nonneg (r - 1/2)]⟩
  have hc : 0 ≤ Estimate.mergeCost 3 r := by
    have h₁ := Real.log_nonpos hr hr'
    have h₂ := Real.log_nonpos (sub_nonneg.mpr hr') (by linarith)
    apply div_nonneg _ (Real.log_nonneg (by norm_num))
    norm_num [one_div, Real.log_inv]
    exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr') h₂).trans
      (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hr h₁))
  linarith only [hs, hc]

theorem scalarRates_subset {n : ℕ} (hn : 0 < n) : scalarRates ⊆ steeringRates n := by
  rintro _ ⟨r, hr, hr', rfl⟩
  obtain ⟨F, hF, he⟩ := product_gain n r hr hr'
  refine ⟨F, hF, ?_⟩
  rw [he, mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne']

/-- The block optimisation has exactly the one-coordinate supremum.
This statement concerns the specified spectral cost alone. -/
theorem steering_supremum (n : ℕ) (hn : 0 < n) :
    sSup (steeringRates n) = sSup scalarRates := by
  have hs : scalarRates.Nonempty := ⟨_, 0, le_rfl, zero_le_one, rfl⟩
  have hi := scalarRates_subset hn
  have hu : ∀ v ∈ steeringRates n, v ≤ sSup scalarRates := by
    rintro _ ⟨F, hF, rfl⟩
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n), mul_comm]
    exact walsh_ceiling F hF fun r hr hr' =>
      le_csSup scalarRates_bdd ⟨r, hr, hr', rfl⟩
  exact le_antisymm (csSup_le (hs.mono hi) hu) (csSup_le_csSup ⟨_, hu⟩ hs hi)

end E17.Merge
