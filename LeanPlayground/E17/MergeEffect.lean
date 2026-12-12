module

public import LeanPlayground.E17.RunProduct
public import LeanPlayground.E17.BellBank

/-!
# Pulling a Bell test back through a protocol

A fixed finite score tree evaluates one effect on the input, independently
of which matrix was used to construct the tree. The same tree may therefore
be rerun on any perturbed input.
-/

@[expose] public noncomputable section
namespace E17.Merge

open Matrix
open scoped ComplexOrder Kronecker

/-- The normalised score is a single two-outcome test on the input. -/
theorem effect {H : Type} [Fintype H] [DecidableEq H] {k : ℕ} {R : Bi H} {s : ℝ}
    (h : Score k R s) :
    ∃ E : Bi H, E.PosSemidef ∧ (1-E).PosSemidef ∧ s = (2:ℝ)^k * (E * R).trace.re ∧
      ∀ T : Bi H, Score k T ((2:ℝ)^k * (E * T).trace.re) := by
  induction h with
  | @done H _ _ R size =>
    have : Nonempty H := Fintype.card_pos_iff.mp (by rw [size]; positivity)
    have norm (T : Bi H) : (2:ℝ)^k * (bellProj H * T).trace.re = overlap T := by
      rw [bell_test, size, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
    refine ⟨bellProj H, bellProj_psd H, bellProj_compl_psd H, (norm R).symm, fun T => ?_⟩
    rw [norm]
    exact .done _ size
  | giveUp R =>
    refine ⟨0, PosSemidef.zero, by simpa using (PosSemidef.one (R := ℂ)),
      by simp, fun T => ?_⟩
    simpa using Score.giveUp (k := k) T
  | @round H J I L _ _ _ _ _ _ R A B s ha hb _ ih =>
    choose E hp hq he hs using ih
    let M (i : I) (j : L) := A i ⊗ₖ B i j
    let F := ∑ i, ∑ j, (M i j)ᴴ * E i j * M i j
    have val (T : Bi H) : (2:ℝ)^k * (F * T).trace.re =
        ∑ i, ∑ j, (2:ℝ)^k * (E i j * act (A i) (B i j) T).trace.re := by
      simp only [F, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_assoc (M i j)ᴴ, Matrix.mul_assoc (M i j)ᴴ, Matrix.trace_mul_comm (M i j)ᴴ]
      simp only [Matrix.mul_assoc, M, act, Matrix.kronecker]
    refine ⟨F, ?_, ?_, ?_, fun T => ?_⟩
    · exact Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_sum _ fun j _ =>
        (hp i j).conjTranspose_mul_mul_same _
    · have hu : ∑ i, ∑ j, (M i j)ᴴ * M i j = 1 := round_effect ha hb
      have hq' := Matrix.posSemidef_sum Finset.univ fun i _ =>
        Matrix.posSemidef_sum Finset.univ fun j _ =>
          (hq i j).conjTranspose_mul_mul_same (M i j)
      simpa only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Finset.sum_sub_distrib, hu, F]
        using hq'
    · simp only [val, he]
    · rw [val]
      exact .round ha hb (fun i j => hs i j _)

/-- A change in input of operational distance at most δ costs at most
δ in normalised score, even when the protocol is adaptive. -/
theorem score_close {H : Type} [Fintype H] [DecidableEq H] {k : ℕ} {R T : Bi H}
    {s δ : ℝ} (h : Score k R s) (hc : testClose T R δ) :
    ∃ t, Score k T t ∧ |t - s| ≤ (2:ℝ)^k * δ := by
  obtain ⟨E, hp, hq, rfl, hs⟩ := effect h
  refine ⟨_, hs T, ?_⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^k)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] using hc E hp hq

end E17.Merge
