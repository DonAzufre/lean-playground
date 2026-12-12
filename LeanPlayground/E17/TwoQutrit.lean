module

public import LeanPlayground.E17.BoxCompletion
public import LeanPlayground.E17.TwoPick
public import LeanPlayground.E17.TwoSum
public import LeanPlayground.E17.TwoInstrument
public import LeanPlayground.E17.TwoEntry
public import LeanPlayground.E17.SparsePack
public import LeanPlayground.E17.BellCriterion

/-!
# Two qutrit inputs, one Bell pair, finite two-way LOCC

Keeping six words in a joint filter allows a much smaller error than
first projecting both coordinates onto binary alphabets. This is an
achievability result for a fixed block length.
-/
@[expose] public noncomputable section
namespace E17.Two

theorem reply (j : Fin 3) :
    Score 1 (act A (B j) (copies 3 2)) ((10+8*Real.sqrt (1/2))/36) := by
  have h := pick_round (act A (B j) (copies 3 2)) (x j) (y j) a phases (x_inj j) (y_inj j)
  simp only [overlap, pair_entry, term, reply_sum] at h
  exact h

theorem score : Score 1 (copies 3 2) (5/4 + Real.sqrt (1/2)) := by
  have h := Box.complete_filter (d := 3) (n := 2) (k := 1) (by decide) A
    (by rw [energy]; norm_num) B complete _ reply
  rw [energy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  push_cast at h
  convert h using 1
  ring

end E17.Two
namespace E17

theorem two_qutrit : prepares 3 2 1 ((3 - 2 * Real.sqrt 2) / 8) := by
  refine (prepares_iff_block (by decide : 2 ≤ 3)).mpr ⟨_,Two.score,?_⟩
  have he : Real.sqrt (1/2) = Real.sqrt 2 / 2 := by
    rw [show (1:ℝ)/2 = 2/2^2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [he]
  exact le_of_eq (by ring)

theorem two_qutrit_gap :
    (3 - 2 * Real.sqrt 2) / 8 < 0.021447 ∧ ¬Box.frontPrepares 3 2 2 1 0.021447 := by
  constructor
  · nlinarith only [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  · rw [Box.binary_error (by decide : 2 < 3)]
    norm_num [Box.binaryValue, Box.average]

end E17
