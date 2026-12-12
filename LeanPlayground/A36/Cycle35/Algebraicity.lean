module

public import LeanPlayground.A36.ThreePrime.Slices
public import LeanPlayground.A36.Cycle35.Transfer

/-! # The two-stage support obstruction on the 35-cycle -/

@[expose] public section

namespace A36.Cycle35
open ThreePrime

theorem algebraic (t : ℝ) (hu : Uniform (phase (n := 35) t)) (i : ZMod 35) :
    IsAlgebraic ℚ (phase t i) := by
  by_contra hi
  have hc : Nat.Coprime 5 7 := by decide
  obtain ⟨V, _, f, s, ⟨b, hb⟩, hs, hw, _, hthin⟩ := leading (by decide) t hu i hi
  obtain ⟨w, u, A, h₁, h₂, hsym, hsize, hfreq⟩ := grid_slices hc V f hs hw
  let F := fun r j => f (grid hc (r,j))
  refine Cycle35.transfer w u h₁ h₂ F ?_ ?_ ?_ A hsym hsize hfreq
  · obtain ⟨⟨r,j⟩, rfl⟩ := (grid hc).surjective b
    exact ⟨r,j,hb⟩
  · intro r
    have h := hthin _ _ (grid_prod_row hc (by decide) s r)
    rw [ZMod.card] at h
    change 2 * weight (F r) ≤ 7 at h
    omega
  · intro j
    have h := hthin _ _ (grid_prod_col hc (by decide) s j)
    rw [ZMod.card] at h
    change 2 * weight (fun r => F r j) ≤ 5 at h
    omega

end A36.Cycle35
