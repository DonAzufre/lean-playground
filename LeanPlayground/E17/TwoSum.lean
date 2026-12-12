module

public import LeanPlayground.E17.TwoBasic

/-! # Sum of the Bell matrix elements after the last conditional measurements -/

@[expose] public noncomputable section
namespace E17.Two

private theorem b_eq (j i : Fin 3) (l t : Fin 2) :
    b j (y j i l t) = if (i = 0 ∧ l = 1) ∨ (i ≠ 0 ∧ l ≠ t)
      then (Real.sqrt (1/2) : ℂ) else 1 := by
  have h : ∀ (j i : Fin 3) (l t : Fin 2),
      (y j i l t).1 ≠ j ∧ (y j i l t).2.1 ≠ j ∧
      ((y j i l t).1 = (y j i l t).2.1 ↔ (i = 0 ∧ l = 1) ∨ (i ≠ 0 ∧ l ≠ t)) := by
    decide
  obtain ⟨h₁,h₂,h₃⟩ := h j i l t
  simp [b, h₁, h₂, h₃]

theorem reply_sum (j : Fin 3) :
    (∑ i : Fin 3, ∑ l : Fin 2,
      (∑ t : Fin 2, ∑ u : Fin 2,
        if i = 0 ∧ l = 1 then (0:ℂ) else b j (y j i l t) * b j (y j i l u) / 36).re) =
    (10+8*Real.sqrt (1/2))/36 := by
  have ht := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)
  simp only [b_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  generalize Real.sqrt (1/2) = z at ht ⊢
  norm_num [Complex.div_re]
  nlinarith only [ht]
end E17.Two
