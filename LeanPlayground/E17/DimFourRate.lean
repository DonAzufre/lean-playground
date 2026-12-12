module

public import LeanPlayground.E17.DimFourBasic
public import LeanPlayground.E17.DistanceRate
public import LeanPlayground.E17.MomentRate
public import LeanPlayground.E17.SixthCut

/-!
# The third-moment converse in dimension four

The single-copy rank is six and the local dimension is four. The rank
factor in the pure-state estimate and the two trace budgets therefore
give the effective moment constant (8/β)(6/4)³ = 27/β.
-/

@[expose] public noncomputable section
namespace E17.DimFour
open Matrix

theorem upper {β : ℝ} (hb : 2 ≤ β)
    (hpur : ∀ n : ℕ, ∀ M : Matrix (word 4 n) (word 4 n) ℂ, supported (copies 4 n) M →
      (8/β)^n * sixth M ≤ (hs2 M)^3) :
    LOCC 4 ≤ Real.log (64*β/27) / (4 * Real.log 2) := by
  have hβ : 0 < β := by linarith
  have hcut (n : ℕ) : CutEstimateAt 4 3 (27/β) n := by
    rw [show 27/β = 8/β * (pairRank 4 / (4:ℕ))^3 by norm_num [pairRank]]
    apply estimate_of_pure_dim (by decide) (by positivity) (by decide) sixth (hpur n)
    intro J _ _ _ A
    exact sixth_cut A
  have he : Real.log (64*β/27) = (3:ℝ) * Real.log 4 - Real.log (27/β) := by
    rw [show (64:ℝ)*β/27 = 4^3/(27/β) by field_simp; ring,
      Real.log_div (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
  have h := rate_le_budget_dim (by decide : 2 ≤ 4) (ok := block 4)
    (fun _ _ _ h => h.budgetAt (by decide)) (by decide : 0 < 3) (by positivity) hcut
    (by push_cast; rw [← he]; exact Real.log_nonneg (by linarith))
  rw [LOCC_eq (by decide : 2 ≤ 4), he]
  norm_num at h
  exact h

end E17.DimFour
