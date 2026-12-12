module

public import LeanPlayground.E17.Sparse

/-!
# A row-sparse converse for every dimension

Each output row of a sparse product Kraus operator selects one matrix
entry of the state, up to a scalar. The largest absolute entry of the
input controls the Bell overlap of every branch. Completeness sums the
resulting Hilbert–Schmidt costs without a factor for the number of branches.
-/

@[expose] public noncomputable section
namespace E17

open Matrix

private theorem rho_entry_bound {d : ℕ} (hd : 2 ≤ d) (i j : Fin d × Fin d) :
    (d : ℝ) * (d - 1) * ‖rho d i j‖ ≤ 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d : ℝ) * (d - 1) := mul_pos (by linarith) (by linarith)
  have he : (d : ℂ) * (d - 1) = (((d : ℝ) * (d - 1) : ℝ) : ℂ) := by push_cast; rfl
  rw [rho, Matrix.smul_apply, smul_eq_mul, he, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hp.le, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  simp only [wedge, Matrix.of_apply]
  split <;> split <;> simp

theorem copies_entry_bound {d n : ℕ} (hd : 2 ≤ d) (i j : word d n × word d n) :
    volume d n * ‖copies d n i j‖ ≤ 1 := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d : ℝ) * (d - 1) := mul_pos (by linarith) (by linarith)
  induction n with
  | zero =>
    revert i j
    change ∀ i j : Unit × Unit, volume d 0 * ‖trivialPair i j‖ ≤ 1
    rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩
    simp [volume, trivialPair]
  | succ n ih =>
    revert i j
    change ∀ i j : (Fin d × word d n) × (Fin d × word d n),
      volume d (n + 1) * ‖par (rho d) (copies d n) i j‖ ≤ 1
    intro i j
    simp only [par, Matrix.of_apply, volume, pow_succ', norm_mul]
    rw [mul_mul_mul_comm]
    exact (mul_le_of_le_one_left (mul_nonneg (pow_nonneg hp.le _) (norm_nonneg _))
      (rho_entry_bound hd _ _)).trans (ih _ _)

variable {O H : Type} [Fintype O] [Fintype H] [DecidableEq H]

theorem hs2_pick (x : O → H) (a : O → ℂ) : hs2 (pick x a) = ∑ i, ‖a i‖ ^ 2 := by
  rw [hs2, Matrix.trace_mul_comm]
  simp [Matrix.trace, Matrix.mul_apply, Complex.re_sum, pick,
    apply_ite (starRingEnd ℂ), mul_ite, ite_mul, Complex.mul_conj]
  simp only [Complex.normSq_eq_norm_sq]

omit [Fintype O] in
private theorem pick_entry (x y : O → H) (a b : O → ℂ) (R : Bi H) (i j : O) :
    act (pick x a) (pick y b) R (i, i) (j, j) =
      (a i * b i) * R (x i, y i) (x j, y j) * star (a j * b j) := by
  simp [act, Matrix.kronecker, Matrix.mul_apply, Fintype.sum_prod_type, pick,
    apply_ite (star : ℂ → ℂ), mul_ite, ite_mul]

theorem sparse_leaf {d n : ℕ} (hd : 2 ≤ d) {A B : Matrix O (word d n) ℂ}
    (ha : RowSparse A) (hb : RowSparse B) :
    volume d n * overlap (act A B (copies d n)) ≤ hs2 A * hs2 B := by
  obtain ⟨x, a, rfl⟩ := ha
  obtain ⟨y, b, rfl⟩ := hb
  rw [hs2_pick, hs2_pick]
  apply le_trans _ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖))
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hv : 0 ≤ volume d n := pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) _
  rw [overlap, sq, Finset.sum_mul]
  simp only [Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [pick_entry]
  refine (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hv).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_star, norm_mul]
  calc
    _ = (volume d n * ‖copies d n (x i, y i) (x j, y j)‖) *
        (‖a i‖ * ‖b i‖ * (‖a j‖ * ‖b j‖)) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (copies_entry_bound hd _ _)

/-- A complete family pays the trace of the identity on the joint
input space, independently of the output space. -/
theorem ProductTP.sparse_overlap {d n : ℕ} (hd : 2 ≤ d) {I : Type} [Fintype I]
    {A B : I → Matrix O (word d n) ℂ} (ht : ProductTP A B)
    (ha : ∀ i, RowSparse (A i)) (hb : ∀ i, RowSparse (B i)) :
    volume d n * overlap (∑ i, act (A i) (B i) (copies d n)) ≤ ((d : ℝ) ^ n) ^ 2 := by
  have he : overlap (∑ i, act (A i) (B i) (copies d n)) =
      ∑ i, overlap (act (A i) (B i) (copies d n)) := by
    unfold overlap
    simp only [Matrix.sum_apply, ← Complex.re_sum]
    congr 1
    exact Finset.sum_comm_cycle
  have hid : (1 : Bi (word d n)).trace.re = ((d : ℝ) ^ n) ^ 2 := by
    rw [Matrix.trace_one, Complex.natCast_re, Fintype.card_prod, word_card, Nat.cast_mul,
      Nat.cast_pow, sq]
  rw [he, Finset.mul_sum, ← hid, ← ht.sum_trace 1, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [trace_act_one]
  exact sparse_leaf hd (ha i) (hb i)

/-- Bell fidelity at block length `n` is bounded by the ratio of input
dimension to `d - 1`, raised to `n` and divided by the output dimension. -/
theorem sparse_bound {d n k : ℕ} {δ : ℝ} (hd : 2 ≤ d) (h : sparseBlock d n k δ) :
    (2 : ℝ) ^ k * (1 - δ) ≤ ((d : ℝ) / (d - 1)) ^ n := by
  obtain ⟨I, _, A, B, ht, ha, hb, hclose⟩ := h
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d : ℝ) - 1 := by linarith
  have hv : 0 < volume d n := pow_pos (mul_pos (by linarith) hp) _
  have hf := hclose.bell_error
  simp only [Out, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hf
  have hl : (2 : ℝ) ^ k * (1 - δ) ≤ overlap (∑ i, act (A i) (B i) (copies d n)) := by
    rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ k)]
    linarith only [hf]
  refine hl.trans (le_of_mul_le_mul_left ((ht.sparse_overlap hd ha hb).trans_eq ?_) hv)
  rw [volume, ← mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
  congr 1
  rw [mul_assoc, mul_div_cancel₀ _ hp.ne', sq]

end E17
