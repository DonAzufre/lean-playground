module

public import LeanPlayground.E17.MergeMasks

/-!
# A typical set of masks for the merging cost

A mask selects a block with probability `maskProb` and rank `maskCost`.
We center the log of their ratio and bound its upper tail using the
second moment of a sum of independent two-valued variables.
-/

@[expose] public noncomputable section
namespace E17.Merge
open Filter

private theorem moment (r : ℝ) (Y : Bool → ℝ)
    (hc : r * Y true + (1 - r) * Y false = 0) (n : ℕ) (a : ℝ) :
    (∑ b : Fin n → Bool, maskProb r b * (a + ∑ i, Y (b i)) ^ 2) =
      a ^ 2 + n * (r * Y true ^ 2 + (1 - r) * Y false ^ 2) := by
  induction n generalizing a with
  | zero => simp [maskProb]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => Bool)),
      Fintype.sum_prod_type]
    have split (t : Bool) (b : Fin n → Bool) :
        maskProb r (Fin.cons (α := fun _ : Fin (n + 1) => Bool) t b) *
          (a + ∑ i, Y (Fin.cons (α := fun _ : Fin (n + 1) => Bool) t b i)) ^ 2 =
        (if t then r else 1 - r) * (maskProb r b * ((a + Y t) + ∑ i, Y (b i)) ^ 2) := by
      simp only [maskProb, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
        Fin.cons_succ, ← add_assoc, mul_assoc]
    simp only [Fin.consEquiv_apply, split, ← Finset.mul_sum, ih, Fintype.sum_bool,
      Bool.false_eq_true, ite_true, ite_false, Nat.cast_succ]
    linarith only [congrArg (fun x : ℝ => 2 * a * x) hc]

private theorem maskProb_pos {r : ℝ} (hr : 0 < r) (hr' : 0 < 1 - r)
    {n : ℕ} (b : Fin n → Bool) : 0 < maskProb r b :=
  Finset.prod_pos fun _ _ => iteInduction (fun _ => hr) (fun _ => hr')

private theorem tail_bound {r η δ : ℝ} (hr : 0 < r) (hr' : 0 < 1 - r)
    (Y : Bool → ℝ) (hc : r * Y true + (1 - r) * Y false = 0) (hη : 0 < η)
    {n : ℕ} (hn : 0 < n) (hv : r * Y true ^ 2 + (1 - r) * Y false ^ 2 ≤ δ * η ^ 2 * n)
    (S : Finset (Fin n → Bool)) (hs : ∀ b ∈ S, η * n < ∑ i, Y (b i)) :
    ∑ b ∈ S, maskProb r b ≤ δ := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (η * (n : ℝ)) ^ 2)
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ b ∈ S, maskProb r b * (0 + ∑ i, Y (b i)) ^ 2 := by
      apply Finset.sum_le_sum
      intro b hb
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (hs b hb).le _) (maskProb_pos hr hr' b).le
    _ ≤ ∑ b : Fin n → Bool, maskProb r b * (0 + ∑ i, Y (b i)) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun b =>
        mul_nonneg (maskProb_pos hr hr' b).le (sq_nonneg _)
    _ ≤ _ := by
      rw [moment r Y hc n 0]
      linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- For any rate above the merging cost, retain almost all the probability
mass using an arbitrarily small fraction of the rank budget. -/
theorem typical {d : ℕ} (hd : 3 ≤ d) {r z : ℝ} (hr : 0 < r)
    (hr' : r < ((d : ℝ) - 2) / (d - 1)) (hz : Estimate.mergeCost d r < z)
    (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∃ S : Finset (Fin n → Bool),
      (∑ b ∈ Sᶜ, maskProb r b) ≤ δ ∧ (∑ b ∈ S, maskCost d b) ≤ δ * (2 : ℝ) ^ ⌈z * n⌉₊ := by
  classical
  have hd' : 3 ≤ (d : ℝ) := by exact_mod_cast hd
  have ha : 0 < (d : ℝ) - 2 := by linarith
  have hb : 0 < 1 - r :=
    sub_pos.mpr (hr'.trans ((div_lt_one (by linarith : 0 < (d : ℝ) - 1)).mpr (by linarith)))
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let μ := r * Real.log (((d : ℝ) - 2) / r) - (1 - r) * Real.log (1 - r)
  let Y (t : Bool) :=
    Real.log (if t then (d : ℝ) - 2 else 1) - Real.log (if t then r else 1 - r) - μ
  have hc : r * Y true + (1 - r) * Y false = 0 := by
    simp [Y, μ, Real.log_div ha.ne' hr.ne']
    ring
  let η := (z * Real.log 2 - μ) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr ((div_lt_iff₀ h₂).mp hz))
  have hvar : Tendsto (fun n : ℕ => δ * η ^ 2 * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have hgap : Tendsto (fun n : ℕ => η * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hη
  filter_upwards [eventually_gt_atTop 0,
    hvar.eventually (eventually_ge_atTop (r * Y true ^ 2 + (1 - r) * Y false ^ 2)),
    hgap.eventually (eventually_ge_atTop (-Real.log δ))] with n hn hv hg
  let S := Finset.univ.filter fun b : Fin n → Bool => (∑ i, Y (b i)) ≤ η * n
  refine ⟨S, tail_bound hr hb Y hc hη hn hv Sᶜ ?_, ?_⟩
  · intro b h
    exact lt_of_not_ge fun hs => Finset.mem_compl.mp h
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
  have hp := maskProb_pos (n := n) hr hb
  calc
    _ ≤ ∑ b ∈ S, (δ * (2 : ℝ) ^ ⌈z * n⌉₊) * maskProb r b := by
      apply Finset.sum_le_sum
      intro b h
      have hm : 0 < maskCost d b :=
        Finset.prod_pos fun _ _ => iteInduction (fun _ => ha) (fun _ => zero_lt_one)
      have he : ∑ i, Y (b i) =
          Real.log (maskCost d b) - Real.log (maskProb r b) - n * μ := by
        unfold maskCost maskProb
        rw [Real.log_prod (fun _ _ => by split <;> positivity),
          Real.log_prod (fun _ _ => by split <;> positivity)]
        simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
      have hs : (∑ i, Y (b i)) ≤ η * n := (Finset.mem_filter.mp h).2
      rw [he] at hs
      have hpb := hp b
      rw [← Real.log_le_log_iff hm (by positivity), Real.log_mul (by positivity) hpb.ne',
        Real.log_mul hδ.ne' (by positivity), Real.log_pow]
      unfold η at hs hg
      linarith only [hs, hg, mul_le_mul_of_nonneg_right (Nat.le_ceil (z * n)) h₂.le]
    _ ≤ ∑ b : Fin n → Bool, (δ * (2 : ℝ) ^ ⌈z * n⌉₊) * maskProb r b :=
      Finset.sum_le_univ_sum_of_nonneg fun b => mul_nonneg (by positivity) (hp b).le
    _ = _ := by rw [← Finset.mul_sum, maskProb_sum, mul_one]

end E17.Merge
