module

public import LeanPlayground.E17.SparseExact
public import LeanPlayground.E17.ZeroTest

/-!
# Zero-error rates of two classes of separable channels

For each sufficiently large input size the complete channel must return
exactly the prescribed number of Bell pairs. Both row restrictions have
the same rate under this requirement as under vanishing error.
-/

@[expose] public noncomputable section
namespace E17
open Filter Matrix
open scoped ComplexOrder

/-- Supremum of fixed rates attained with zero error on every sufficiently
large block. The target length is rounded down separately at each size. -/
def zeroRate (ok : ℕ → ℕ → ℝ → Prop) : ℝ :=
  sSup (insert 0 {r : ℝ | 0 ≤ r ∧ ∀ᶠ n : ℕ in atTop, ok n ⌊r*n⌋₊ 0})

variable {d n k : ℕ}

/-- Exact equality of the unconditional output with the Bell projector. -/
theorem sparse_exact_output (hd : 2 ≤ d) (h : 2 * ((2:ℝ)^k-1) ≤ ((d:ℝ)/(d-1))^n) :
    ∃ (I : Type) (_ : Fintype I) (A B : I → Matrix (Out k) (word d n) ℂ),
      ProductTP A B ∧ (∀ i, RowSparse (A i)) ∧ (∀ i, RowSparse (B i)) ∧
      (∑ i, act (A i) (B i) (copies d n)) = bellProj (Out k) := by
  obtain ⟨I, _, A, B, ht, ha, hb, he⟩ := sparse_exact hd h
  obtain ⟨hp, htr⟩ := copies_state hd n
  refine ⟨I, inferInstance, A, B, ht, ha, hb, he.eq_bell ?_ ?_⟩
  · exact Matrix.posSemidef_sum _ fun i _ =>
      hp.mul_mul_conjTranspose_same (Matrix.kronecker (A i) (B i))
  · rw [Matrix.trace_sum, ht.sum_trace, htr]

private theorem zero_eq (hd : 2 ≤ d) {ok : ℕ → ℕ → ℝ → Prop}
    (hf : fixedRate ok = Real.log ((d:ℝ)/(d-1)) / Real.log 2)
    (hi : ∀ n k, sparseBlock d n k 0 → ok n k 0)
    (hm : ∀ n k δ, 0 < δ → ok n k 0 → ok n k δ) :
    zeroRate ok = Real.log ((d:ℝ)/(d-1)) / Real.log 2 := by
  let S := insert 0 {r : ℝ | 0 ≤ r ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ok n ⌊r*n⌋₊ δ}
  let Z := insert 0 {r : ℝ | 0 ≤ r ∧ ∀ᶠ n : ℕ in atTop, ok n ⌊r*n⌋₊ 0}
  have hpos : 0 < Real.log ((d:ℝ)/(d-1)) / Real.log 2 := by
    have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
    apply div_pos (Real.log_pos _) (Real.log_pos (by norm_num))
    exact (one_lt_div (by linarith : 0 < (d:ℝ)-1)).mpr (by linarith)
  have hb : BddAbove S := by
    by_contra h
    change sSup S = _ at hf
    rw [csSup_of_not_bddAbove h, Real.sSup_empty] at hf
    exact hpos.ne hf
  have hsub : Z ⊆ S := by
    apply Set.insert_subset_insert
    rintro r ⟨hr, h⟩
    exact ⟨hr, fun δ hδ => h.mono fun n hn => hm n _ δ hδ hn⟩
  refine le_antisymm ((csSup_le_csSup hb ⟨0, Set.mem_insert _ _⟩ hsub).trans_eq hf) ?_
  have hb' := hb.mono hsub
  have hz : 0 ≤ zeroRate ok := le_csSup hb' (Set.mem_insert _ _)
  by_contra! hlt
  obtain ⟨r, h₁, h₂⟩ := exists_between hlt
  have hr := hz.trans h₁.le
  apply h₁.not_ge
  apply le_csSup hb'
  exact Set.mem_insert_of_mem _ ⟨hr, (sparse_zero_achievable hd hr h₂).mono
    fun n hn => hi n _ hn⟩

theorem sparse_zero_rate (hd : 2 ≤ d) :
    zeroRate (sparseBlock d) = Real.log ((d:ℝ)/(d-1)) / Real.log 2 := by
  apply zero_eq hd (sparse_rate hd) (fun _ _ h => h)
  rintro n k δ hδ ⟨I, _, A, B, ht, ha, hb, he⟩
  exact ⟨I, inferInstance, A, B, ht, ha, hb, fun M h h' => (he M h h').trans hδ.le⟩

theorem product_zero_rate (hd : 2 ≤ d) :
    zeroRate (ProductRows.ProductBlock d) = Real.log ((d:ℝ)/(d-1)) / Real.log 2 := by
  apply zero_eq hd (ProductRows.rate hd) (fun _ _ h => h.to_product)
  rintro n k δ hδ ⟨I, _, A, B, ht, ha, he⟩
  exact ⟨I, inferInstance, A, B, ht, ha, fun M h h' => (he M h h').trans hδ.le⟩

end E17
