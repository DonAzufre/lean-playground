module

public import LeanPlayground.A36.ThreePrime.Slices
public import LeanPlayground.A36.Ternary.Transfer

/-! # Algebraicity for cycles of length a coprime factor times a positive power of three -/

@[expose] public section

namespace A36.Ternary

open ThreePrime

theorem algebraic {q d : ℕ} [NeZero q] [NeZero (d * 3)] (hq : 1 < q)
    (hcop : Nat.Coprime q 3) (hcore : Obstruction q d)
    (hd : ∃ k : ℕ, d = 3 ^ k) (t : ℝ)
    (hu : Uniform (phase (n := q * (d * 3)) t)) (i : ZMod (q * (d * 3))) :
    IsAlgebraic ℚ (phase t i) := by
  by_contra hi
  have hc : Nat.Coprime q (d * 3) := by
    obtain ⟨k, rfl⟩ := hd
    rw [← pow_succ]
    exact hcop.pow_right _
  have hpos : 1 < q * (d * 3) :=
    one_lt_mul_of_lt_of_le hq (NeZero.pos (d * 3))
  obtain ⟨V, _, f, s, ⟨b, hb⟩, hs, hw, _, hthin⟩ := leading hpos t hu i hi
  obtain ⟨w, u, T, h₁, h₂, _, hsize, hfreq⟩ := grid_slices hc V f hs hw
  let F := fun r j => f (grid hc (r,j))
  have hn := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mp hcop.symm
  refine transfer hcore hn hd w u h₁ h₂ F ?_ ?_ ?_ T hsize hfreq
  · obtain ⟨⟨r,j⟩, rfl⟩ := (grid hc).surjective b
    exact ⟨r,j,hb⟩
  · intro r k hk
    have h := hthin _ _ (grid_prod_block hc (by decide) s r k hk)
    rw [ZMod.card] at h
    change 2 * weight (fun j : ZMod 3 => F r ↑(k + d * j.val)) ≤ 3 at h
    omega
  · intro j
    have h := hthin _ _ (grid_prod_col hc hq s j)
    rw [ZMod.card] at h
    change 2 * weight (fun r => F r j) ≤ q at h
    omega

end A36.Ternary
