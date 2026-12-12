module

public import LeanPlayground.E17.DoubleBudget
public import LeanPlayground.E17.RunProduct
public import LeanPlayground.E17.SparseZeroRate

/-!
# Exact classification of two inputs to one Bell pair under SEP

The threshold for zero error is d ≤ 3. For every larger dimension
there is a positive error floor, uniform over the size of the Kraus
family. This also excludes approximation by unbounded sequences of
finite LOCC protocols on those two inputs.
-/

@[expose] public noncomputable section
namespace E17
namespace Double
open Matrix

variable {d : ℕ}

private theorem joint {c C : ℝ} (hd : 2 ≤ d)
    (h : ∀ A B : FilterMat d, gain A B ≤ c * (hs2 A * hs2 B) + C * loss A B)
    {I : Type} [Fintype I] {A B : I → FilterMat d} (ht : ProductTP A B) :
    let s := overlap (∑ i, act (A i) (B i) (copies d 2))
    s ≤ c * (d:ℝ)^4 + C * (2 - s) := by
  have he : overlap (∑ i, act (A i) (B i) (copies d 2)) = ∑ i, gain (A i) (B i) := by
    unfold gain overlap
    simp only [Matrix.sum_apply, ← Complex.re_sum]
    congr 1
    exact Finset.sum_comm_cycle
  have h₀ : (∑ i, hs2 (A i) * hs2 (B i)) = (d:ℝ)^4 := by
    simp only [← trace_act_one]
    rw [← Complex.re_sum, ht.sum_trace,
      Matrix.trace_one, Complex.natCast_re, Fintype.card_prod, word_card, Nat.cast_mul,
      Nat.cast_pow]
    ring
  have h₁ : (∑ i, loss (A i) (B i)) = 2 - ∑ i, gain (A i) (B i) := by
    simp only [loss, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.re_sum,
      ht.sum_trace, (copies_state hd 2).2, Complex.one_re, one_mul]
  have h' := Finset.sum_le_sum (s := Finset.univ) fun i _ => h (A i) (B i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h₀, h₁] at h'
  dsimp only
  rwa [he]

theorem gap (hd : 4 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {I : Type} [Fintype I] (A B : I → FilterMat d),
      ProductTP A B → overlap (∑ i, act (A i) (B i) (copies d 2)) ≤ 2 * (1-ε) := by
  have hd' : 4 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd₀ : 0 < (d:ℝ) := by linarith
  have hp : 0 < (d:ℝ)-1 := by linarith
  have hv : 0 < volume d 2 := pow_pos (mul_pos hd₀ hp) _
  have hu : (volume d 2)⁻¹ < 2 / (d:ℝ)^4 := by
    rw [← one_div, div_lt_div_iff₀ hv (by positivity), one_mul, volume, mul_pow,
      show (d:ℝ)^4 = (d:ℝ)^2 * d^2 by ring]
    have h : (d:ℝ)^2 < 2 * ((d:ℝ)-1)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hd') hd₀.le]
    linarith only [mul_lt_mul_of_pos_left h (pow_pos hd₀ 2)]
  obtain ⟨c,hc,hc'⟩ := exists_between hu
  have hpos : 0 < 2-c*(d:ℝ)^4 := sub_pos.mpr ((lt_div_iff₀ (by positivity)).mp hc')
  have hd₂ : 2 ≤ d := by omega
  obtain ⟨C,hC,h⟩ := budget hd₂ hc
  refine ⟨(2-c*(d:ℝ)^4)/(2*(1+C)), by positivity, ?_⟩
  intro I _ A B ht
  have hh := joint hd₂ h ht
  dsimp only at hh
  rw [mul_sub, mul_one, ← mul_div_assoc, le_sub_comm]
  rw [div_le_iff₀ (by positivity)]
  linarith only [hh]

end Double

/-- One number works for every complete separable two-copy protocol. -/
theorem two_copy_error {d : ℕ} (hd : 4 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {I : Type} [Fintype I] (A B : I → Double.FilterMat d),
      ProductTP A B → ∀ δ : ℝ,
      testClose (∑ i, act (A i) (B i) (copies d 2)) (bellProj (Fin 2)) δ → ε ≤ δ := by
  obtain ⟨ε,hε,h⟩ := Double.gap hd
  refine ⟨ε,hε,fun A B ht δ he => ?_⟩
  have hb := he.bell_error
  rw [Fintype.card_fin, Nat.cast_ofNat] at hb
  linarith only [hb,h A B ht]

theorem two_copy_closure {d : ℕ} (hd : 4 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, preparesClosure d 2 1 δ → ε ≤ δ := by
  obtain ⟨ε,hε,h⟩ := two_copy_error hd
  refine ⟨ε,hε,fun δ hh => le_of_forall_pos_le_add fun η hη => ?_⟩
  obtain ⟨T,hr,he⟩ := hh.approx hη
  obtain ⟨I,_,A,B,ht,rfl⟩ := hr.productTP
  exact h A B ht _ he

/-- Exact two-to-one conversion by arbitrary finite separable operations. -/
theorem two_copy_sep_iff {d : ℕ} (hd : 2 ≤ d) :
    (∃ (I : Type) (_ : Fintype I) (A B : I → Matrix (Fin 2) (word d 2) ℂ),
      ProductTP A B ∧ (∑ i, act (A i) (B i) (copies d 2)) = bellProj (Fin 2)) ↔ d ≤ 3 := by
  constructor
  · rintro ⟨I,_,A,B,ht,he⟩
    by_contra! hh
    obtain ⟨ε,hε,h⟩ := two_copy_error (show 4 ≤ d by omega)
    exact hε.not_ge (h A B ht 0 (by rw [he]; intro M _ _; simp))
  · intro h
    have hu : 2*((2:ℝ)^1 - 1) ≤ ((d:ℝ)/(d-1))^2 := by
      interval_cases d <;> norm_num
    obtain ⟨I,_,A,B,ht,_,_,he⟩ := sparse_exact_output hd hu
    exact ⟨I,inferInstance,A,B,ht,he⟩

end E17
