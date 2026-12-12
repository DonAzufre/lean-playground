module

public import LeanPlayground.E17.Results
public import LeanPlayground.E17.Output

/-!
# Operational meaning of the score

Here the protocol constructs one joint output matrix, with no transcript
discarded from the trace. Error is measured by all binary tests. An output
on the closure of the set of finite protocols can also be approximated
by a finite protocol to any desired accuracy.
-/

@[expose] public noncomputable section
namespace E17
open scoped ComplexOrder

/-- Exactly k Bell pairs as target, including the case k = 0. -/
abbrev Out (k : ℕ) := Fin (2^k)

instance (k : ℕ) : Nonempty (Out k) := ⟨⟨0, by positivity⟩⟩

def prepares (d n k : ℕ) (δ : ℝ) : Prop :=
  ∃ S, Run (Out k) (copies d n) S ∧ testClose S (bellProj (Out k)) δ

/-- Approximation by finite protocols for the given input state. -/
def preparesClosure (d n k : ℕ) (δ : ℝ) : Prop :=
  ∃ T : Bi (Out k), T.PosSemidef ∧ T.trace = 1 ∧ testClose T (bellProj (Out k)) δ ∧
    ∀ η : ℝ, 0 < η → ∃ S, Run (Out k) (copies d n) S ∧ testClose S T η

variable {d n k : ℕ} {δ : ℝ}

theorem prepares.in_closure (h : prepares d n k δ) (hd : 2 ≤ d) : preparesClosure d n k δ := by
  obtain ⟨S, r, e⟩ := h
  have ht := copies_state hd n
  exact ⟨S, r.psd ht.1, r.trace_eq.trans ht.2, e, fun η hη => ⟨S, r, fun M _ _ => by simp [hη.le]⟩⟩

theorem preparesClosure.approx (h : preparesClosure d n k δ) {η : ℝ} (hη : 0 < η) :
    prepares d n k (δ + η) := by
  obtain ⟨T, _, _, ht, h⟩ := h
  obtain ⟨S, hs, he⟩ := h η hη
  refine ⟨S, hs, fun M hm hm' => ?_⟩
  rw [show S - bellProj (Out k) = T - bellProj (Out k) + (S-T) by abel,
    Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  exact (abs_add_le _ _).trans (add_le_add (ht M hm hm') (he M hm hm'))

theorem prepares.to_block (h : prepares d n k δ) : block d n k δ := by
  obtain ⟨S, hr, h⟩ := h
  refine ⟨overlap S, hr.score (Fintype.card_fin _), ?_⟩
  have h' := h.bell_error
  simp only [Out, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h'
  rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < (2:ℝ)^k)]
  linarith only [h']

theorem block.to_prepares (hd : 2 ≤ d) (h : block d n k δ) :
    prepares d n k (2 * Real.sqrt δ) := by
  obtain ⟨s, hs, hle⟩ := h
  obtain ⟨hp, ht⟩ := copies_state hd n
  obtain ⟨S, hr, hS⟩ := hs.run (Out k) (Fintype.card_fin _) hp
  refine ⟨S, hr, fun M hm hm' => ?_⟩
  apply (testClose_bell (hr.psd hp) (hr.trace_eq.trans ht) M hm hm').trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  simp only [Out, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hh : 1 - δ ≤ overlap S / (2:ℝ)^k := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact hle.trans hS
  linarith only [hh]

end E17
