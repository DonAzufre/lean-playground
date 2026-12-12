module

public import LeanPlayground.E17.MergeProfile
public import LeanPlayground.E17.MergeBounds

/-!
# What can be obtained from compression chains alone?

The supremum is taken over the scaled terminal scores of every finite
chain of numerical transfers. Soundness bounds it by the operational
limit. The separate upper bound concerns only this restricted supremum.
-/

@[expose] public noncomputable section
namespace E17.Estimate

def chainScores : Set ℝ :=
  {x | ∃ (d : ℕ) (v : ℝ), Derives d v ∧ x = ((d:ℝ)-1)*v}

theorem Derives.dim {d : ℕ} {v : ℝ} (p : Derives d v) : 2 ≤ d := by
  cases p with
  | base => exact le_rfl
  | step _ hk hd => exact hk.trans hd.le

theorem chain_bounds :
    1.0838687468 < sSup chainScores ∧
    sSup chainScores ≤ 1 / 0.897981656 ∧
    1 / (0.897981656:ℝ) < 1.113608495 ∧
    sSup chainScores ≤ L := by
  have hL : ∀ x ∈ chainScores, x ≤ L := by
    rintro _ ⟨d, v, p, rfl⟩
    have hd : 2 ≤ (d:ℝ) := by exact_mod_cast p.dim
    exact (mul_le_mul_of_nonneg_left (p.sound Merge.transition)
      (by linarith : 0 ≤ (d:ℝ)-1)).trans (scaled_le_limit p.dim)
  obtain ⟨v, hv, h⟩ := chain_lower
  have hp : ((137619828:ℝ)-1) * v ∈ chainScores := ⟨137619828, v, hv, by norm_num⟩
  have hn : chainScores.Nonempty := ⟨_,hp⟩
  refine ⟨h.trans_le (le_csSup ⟨L,hL⟩ hp), csSup_le hn ?_, by norm_num, csSup_le hn hL⟩
  rintro _ ⟨d, u, p, rfl⟩
  have hd : 2 ≤ (d:ℝ) := by exact_mod_cast p.dim
  apply le_trans (mul_le_mul_of_nonneg_left p.ceiling (by linarith : 0 ≤ (d:ℝ)-1))
  rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

end E17.Estimate
