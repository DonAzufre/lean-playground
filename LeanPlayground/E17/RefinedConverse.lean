module

public import LeanPlayground.E17.RefineDecay
public import LeanPlayground.E17.RefineJensen
public import LeanPlayground.E17.RefinePair
public import LeanPlayground.E17.RefineFinite
public import LeanPlayground.E17.DistanceRate

/-!
# Strict improvement of the qutrit fourth-moment converse

The exchange test suppresses vectors of small product overlap by a factor
exponentially small in the number of inputs. The complementary case already
satisfies the required bound at the level of individual Kraus operators.
-/

@[expose] public noncomputable section
namespace E17

theorem Refine.improved : Refine.Improved := by
  obtain ⟨b, hb, hb', h⟩ := Refine.decay (Refine.amplify_test 10)
  exact ⟨b, hb, hb', fun n => Refine.extend_bound (b^n) (by positivity) h⟩

theorem strict_fourth : LOCC 3 < Real.log (81/8) / (5 * Real.log 2) := by
  rw [LOCC_eq (by decide : 2 ≤ 3)]
  exact Refine.strict_of_improved Refine.improved

theorem strict_fourth_sep :
    rate sepBlock < Real.log (81/8) / (5 * Real.log 2) ∧
    fixedRate sepBlock < Real.log (81/8) / (5 * Real.log 2) :=
  ⟨Refine.sep_strict_of_improved Refine.improved,
    Refine.sep_fixed_strict_of_improved Refine.improved⟩

theorem strict_fourth_finite :
    ∃ a : ℝ, 27/17 ≤ a ∧ a^5 < 81/8 ∧
      ∀ {n k : ℕ} {s : ℝ}, SepScore n k s → s ≤ a^n :=
  Refine.finite_of_improved Refine.improved

/-- A single exponential base works for every LOCC tree and every output length. -/
theorem strict_bell_bound :
    ∃ a : ℝ, 27/17 ≤ a ∧ a^5 < 81/8 ∧
      ∀ {n k : ℕ} {S : Bi (Out k)}, Run (Out k) (copies 3 n) S →
        (bellProj (Out k) * S).trace.re ≤ a^n / (2:ℝ)^k := by
  obtain ⟨a, ha, ha', h⟩ := strict_fourth_finite
  refine ⟨a, ha, ha', ?_⟩
  intro n k S hs
  rw [bell_test]
  simp only [Out, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (h hs.toSepScore) (by positivity)

end E17
