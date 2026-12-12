module

public import LeanPlayground.E17.BoxBasic

/-! # Splitting a local filter into pieces supported on coordinate boxes -/

@[expose] public noncomputable section
namespace E17.Box
open Matrix

/-- Assign each nonzero entry to just one covering box. The pieces have
disjoint supports, so their squared Hilbert–Schmidt norms add exactly.
Zero entries need no choice of label, even for an empty cover. -/
theorem partition {d c n : ℕ} {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix J (word d n) ℂ) (f : I → BoxLabels d c n)
    (ha : ∀ a x, A a x ≠ 0 → ∃ i, inside n (f i) x) :
    ∃ C : I → Matrix J (word d n) ℂ,
      (∀ i a x, ¬inside n (f i) x → C i a x = 0) ∧
      (∑ i, C i) = A ∧ (∑ i, hs2 (C i)) = hs2 A := by
  classical
  choose label hlabel using ha
  let C (i : I) := Matrix.of fun a x =>
    if h : A a x ≠ 0 then (if i = label a x h then A a x else 0) else 0
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i a x hout
    simp only [C, Matrix.of_apply]
    split_ifs with h he
    · exact (hout (he.symm ▸ hlabel a x h)).elim
    all_goals rfl
  · ext a x
    rw [Matrix.sum_apply]
    by_cases h : A a x = 0
    · simp [C, h]
    · simp [C, h]
  · simp only [hs2, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : A a x = 0
    · simp [C, h]
    · rw [Finset.sum_eq_single (label a x h)]
      · simp [C, h]
      · intro i _ hi
        simp [C, h, hi]
      · simp

end E17.Box
