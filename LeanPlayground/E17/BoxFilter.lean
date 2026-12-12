module

public import LeanPlayground.E17.MergeEffect
public import LeanPlayground.E17.BoxCompletion

/-! # Bounding a single local filter by the complete-protocol score -/

@[expose] public noncomputable section
namespace E17.Box
open Matrix
open scoped ComplexOrder

/-- A fixed first filter and its entire continuation inherit the bound
for a complete protocol, multiplied by the probability of that filter. -/
theorem filter_bound {d n k : ℕ} (hd : 2 ≤ d)
    {U : ℝ} (hu : ∀ s : ℝ, Score k (copies d n) s → s ≤ U)
    {J L : Type} [Fintype J] [DecidableEq J] [Fintype L]
    (A : Matrix J (word d n) ℂ) (B : L → Matrix J (word d n) ℂ)
    (hb : Complete B) (s : L → ℝ)
    (hs : ∀ l, Score k (act A (B l) (copies d n)) (s l)) :
    ∑ l, s l ≤ U * hs2 A / (d:ℝ)^n := by
  rcases (hs2_nonneg A).eq_or_lt with hz | ha
  · have h0 : A = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      (by rw [trace_hs2, ← hz, Complex.ofReal_zero])
    have hs0 (l : L) : s l = 0 := by
      obtain ⟨E, _, _, eq, _⟩ := Merge.effect (hs l)
      simpa [h0, act, Matrix.kronecker] using eq
    simp [hs0, ← hz]
  have hd0 : 0 < d := by omega
  have h := hu _ (complete_filter hd A ha B hb s hs)
  rwa [div_le_iff₀ ha, ← le_div_iff₀ (by positivity : 0 < (d:ℝ)^n)] at h

end E17.Box
