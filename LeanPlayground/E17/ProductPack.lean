module

public import LeanPlayground.E17.ProductLeaf
public import LeanPlayground.E17.SparseRate

/-!
# Exact separable rate with product rows on one party

Alice's rows may factor differently for every branch and every output
basis vector. Bob's rows are arbitrary. The trace of the completeness
identity sums the branch bounds, and the sparse sampler approaches the bound.
-/

@[expose] public noncomputable section
namespace E17

open Filter Matrix

variable {d n : ℕ} {O I : Type}

/-- A weighted coordinate vector factors across the copies. -/
theorem ProductRows.Factor.point (x : word d n) (a : ℂ) :
    ProductRows.Factor n (fun y => if x = y then a else 0) := by
  induction n with
  | zero => exact True.intro
  | succ n ih =>
    change Fin d × word d n at x
    refine ⟨fun i => if x.1 = i then 1 else 0,
      fun y => if x.2 = y then a else 0, ih x.2, ?_⟩
    intro y
    change Fin d × word d n at y
    change (if x = y then a else 0) =
      (if x.1 = y.1 then (1 : ℂ) else 0) * (if x.2 = y.2 then a else 0)
    by_cases h : x.1 = y.1 <;> simp [Prod.ext_iff, h]

theorem RowSparse.factor {A : Matrix O (word d n) ℂ} (h : RowSparse A) (j : O) :
    ProductRows.Factor n (A j) := by
  obtain ⟨x, a, rfl⟩ := h
  exact ProductRows.Factor.point (x j) (a j)

namespace ProductRows

/-- A complete family with product rows on Alice's side. -/
def ProductBlock (d n k : ℕ) (δ : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (A B : I → Matrix (Out k) (word d n) ℂ),
    ProductTP A B ∧ (∀ i j, Factor n (A i j)) ∧
    testClose (∑ i, act (A i) (B i) (copies d n)) (bellProj (Out k)) δ

/-- The sum of the leaf costs is exactly the dimension of the joint input. -/
theorem total (hd : 2 ≤ d) [Fintype I] [Fintype O]
    {A B : I → Matrix O (word d n) ℂ} (ht : ProductTP A B)
    (ha : ∀ i j, Factor n (A i j)) :
    overlap (∑ i, act (A i) (B i) (copies d n)) ≤ ((d : ℝ) / (d - 1)) ^ n := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d : ℝ) - 1 := by linarith
  have hv : 0 < volume d n := pow_pos (mul_pos (by linarith) hp) _
  have he : overlap (∑ i, act (A i) (B i) (copies d n)) =
      ∑ i, overlap (act (A i) (B i) (copies d n)) := by
    unfold overlap
    simp only [Matrix.sum_apply, ← Complex.re_sum]
    congr 1
    exact Finset.sum_comm_cycle
  have hid : (1 : Bi (word d n)).trace.re = volume d n * ((d : ℝ) / (d - 1)) ^ n := by
    rw [Matrix.trace_one, Complex.natCast_re, Fintype.card_prod, word_card, Nat.cast_mul,
      Nat.cast_pow, volume, ← mul_pow, ← mul_pow, mul_assoc, mul_div_cancel₀ _ hp.ne']
  apply le_of_mul_le_mul_left _ hv
  rw [he, Finset.mul_sum, ← hid, ← ht.sum_trace 1, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [trace_act_one]
  exact leaf hd _ _ (ha i)

theorem ProductBlock.bound {k : ℕ} {δ : ℝ} (hd : 2 ≤ d) (h : ProductBlock d n k δ) :
    (2 : ℝ) ^ k * (1 - δ) ≤ ((d : ℝ) / (d - 1)) ^ n := by
  obtain ⟨I, _, A, B, ht, ha, hc⟩ := h
  refine le_trans ?_ (total hd ht ha)
  have hf := hc.bell_error
  simp only [Out, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hf
  rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ k)]
  linarith only [hf]

end ProductRows

/-- A single input copy imposes no factorization condition. -/
theorem ProductTP.single (hd : 2 ≤ d) [Fintype I] [Fintype O]
    {A B : I → Matrix O (word d 1) ℂ} (ht : ProductTP A B) :
    overlap (∑ i, act (A i) (B i) (copies d 1)) ≤ (d : ℝ) / (d - 1) := by
  simpa only [pow_one] using ProductRows.total hd ht (fun i j => ProductRows.Factor.one (A i j))

theorem sparseBlock.to_product {k : ℕ} {δ : ℝ} (h : sparseBlock d n k δ) :
    ProductRows.ProductBlock d n k δ := by
  obtain ⟨I, _, A, B, ht, ha, _, hc⟩ := h
  exact ⟨I, inferInstance, A, B, ht, fun i => (ha i).factor, hc⟩

namespace ProductRows

/-- Allowing arbitrary product rows on Alice and arbitrary rows on Bob
retains the exact fixed-length rate of the sparse sampler. -/
theorem rate (hd : 2 ≤ d) :
    fixedRate (ProductBlock d) = Real.log ((d : ℝ) / (d - 1)) / Real.log 2 := by
  let S := insert (0 : ℝ) {r : ℝ | 0 ≤ r ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ProductBlock d n ⌊r * n⌋₊ δ}
  have hu : ∀ r ∈ S, r ≤ Real.log ((d : ℝ) / (d - 1)) / Real.log 2 := by
    have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    rintro r (rfl | ⟨_, h⟩)
    · have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
      apply div_nonneg (Real.log_nonneg _) h₂.le
      exact (one_le_div (by linarith : 0 < (d : ℝ) - 1)).mpr (by linarith)
    rw [le_div_iff₀ h₂]
    by_contra! hlt
    have ht := tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hlt)
    obtain ⟨n, hn, hok⟩ := ((ht.eventually (eventually_gt_atTop (2 * Real.log 2))).and
      (h (1 / 2) (by norm_num))).exists
    have hpow := hok.bound hd
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← div_eq_mul_one_div] at hpow
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, Real.log_pow] at hlog
    linarith only [hn, hlog, mul_lt_mul_of_pos_right (Nat.sub_one_lt_floor (r * n)) h₂]
  refine le_antisymm (csSup_le ⟨0, Set.mem_insert _ _⟩ hu) ?_
  rw [← sparse_rate hd]
  apply csSup_le_csSup (show BddAbove S from ⟨_, hu⟩) ⟨0, Set.mem_insert _ _⟩
  apply Set.insert_subset_insert
  rintro r ⟨hr, h⟩
  refine ⟨hr, fun δ hδ => ?_⟩
  filter_upwards [h δ hδ] with n hn
  exact hn.to_product

end ProductRows
end E17
