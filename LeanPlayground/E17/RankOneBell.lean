module

public import LeanPlayground.E17.Basic
public import Mathlib.Tactic.LinearCombination

/-! # Rank-one summands of a two-dimensional scalar matrix -/

@[expose] public noncomputable section
namespace E17.RankOneBell

abbrev Small := Matrix (Fin 2) (Fin 2) ℂ

def square (M : Small) := ‖M 0 0‖^2 + ‖M 0 1‖^2 + ‖M 1 0‖^2 + ‖M 1 1‖^2

/-- Two rank-at-most-one summands of a scalar matrix have the same
Frobenius norm. Either they cancel, or their diagonals are swapped. -/
theorem equal_square {M N : Small} (hM : M 0 0 * M 1 1 = M 0 1 * M 1 0)
    (hN : N 0 0 * N 1 1 = N 0 1 * N 1 0)
    (h : ∀ i j, M i j + N i j = if i = j then M 0 0 + N 0 0 else 0) :
    square M = square N := by
  have h₁ : M 0 1 = -N 0 1 := eq_neg_of_add_eq_zero_left (by simpa using h 0 1)
  have h₂ : M 1 0 = -N 1 0 := eq_neg_of_add_eq_zero_left (by simpa using h 1 0)
  have h₃ : M 1 1 + N 1 1 = M 0 0 + N 0 0 := by simpa using h 1 1
  rw [h₁,h₂,neg_mul_neg,← hN] at hM
  have hp : (M 0 0 + N 0 0) * (M 0 0 - N 1 1) = 0 := by
    linear_combination hM - M 0 0 * h₃
  unfold square
  rw [h₁,h₂,norm_neg,norm_neg]
  rcases mul_eq_zero.mp hp with hz|hz
  · have hn := eq_neg_of_add_eq_zero_left (h₃.trans hz)
    rw [eq_neg_of_add_eq_zero_left hz,hn,norm_neg,norm_neg]
  · have hn := sub_eq_zero.mp hz
    have hh : M 1 1 = N 0 0 := by linear_combination h₃ + hz
    rw [hn,hh]
    ring

end E17.RankOneBell
