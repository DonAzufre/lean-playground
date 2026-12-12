module

public import LeanPlayground.A36.ThreePrime.Slices
public import LeanPlayground.A36.FiveThree.Transfer

/-! # Algebraicity for cycles of length five times a positive power of three -/

@[expose] public section

namespace A36.FiveThree

open ThreePrime

theorem algebraic {d : ℕ} [NeZero (d * 3)] (hd : ∃ k : ℕ, d = 3 ^ k) (t : ℝ)
    (hu : Uniform (phase (n := 5 * (d * 3)) t)) (i : ZMod (5 * (d * 3))) :
    IsAlgebraic ℚ (phase t i) := by
  by_contra hi
  have hc : Nat.Coprime 5 (d * 3) := by
    obtain ⟨k, rfl⟩ := hd
    rw [← pow_succ]
    exact (by decide : Nat.Coprime 5 3).pow_right _
  have hpos : 1 < 5 * (d * 3) := by have := NeZero.pos (d * 3); omega
  obtain ⟨V, _, f, s, ⟨b, hb⟩, hs, hw, _, hthin⟩ := leading hpos t hu i hi
  obtain ⟨w, u, T, h₁, h₂, _, hsize, hfreq⟩ := grid_slices hc V f hs hw
  let F := fun r j => f (grid hc (r,j))
  refine FiveThree.transfer hd w u h₁ h₂ F ?_ ?_ ?_ T hsize hfreq
  · obtain ⟨⟨r,j⟩, rfl⟩ := (grid hc).surjective b
    exact ⟨r,j,hb⟩
  · intro r k hk
    have h := hthin _ _ (grid_prod_block hc (by decide) s r k hk)
    rw [ZMod.card] at h
    change 2 * weight (fun j : ZMod 3 => F r ↑(k + d * j.val)) ≤ 3 at h
    omega
  · intro j
    have h := hthin _ _ (grid_prod_col hc (by decide) s j)
    rw [ZMod.card] at h
    change 2 * weight (fun r => F r j) ≤ 5 at h
    omega

end A36.FiveThree
