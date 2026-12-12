module

public import LeanPlayground.A36.ThreePrime.Slices
public import LeanPlayground.A36.ThreePrime.Transfer
public import Mathlib.Algebra.IsPrimePow

/-! # Algebraicity for cycles of length three times a prime power -/

@[expose] public section

namespace A36.ThreePrime
open Finset

theorem algebraic {d p : ℕ} [NeZero (d*p)] [NeZero p] [Fact p.Prime]
    (hp : 3 < p) (hd : ∃ k : ℕ, d = p ^ k) (t : ℝ)
    (hu : Uniform (phase (n := 3 * (d*p)) t)) (i : ZMod (3 * (d*p))) :
    IsAlgebraic ℚ (phase t i) := by
  classical
  by_contra hi
  have hc : Nat.Coprime 3 (d*p) := by
    obtain ⟨k, rfl⟩ := hd
    rw [← pow_succ]
    exact ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) hp)).symm.pow_right _
  have hpos : 1 < 3 * (d*p) := by have := NeZero.pos (d*p); omega
  obtain ⟨V, _, f, s, ⟨b,hb⟩, hsym, heq, _, hthin⟩ := leading hpos t hu i hi
  let F := fun r j => f (grid hc (r,j))
  have hcol (r r' : ZMod 3) (j : ZMod (d*p)) (hr : F r j ≠ 0)
      (hr' : F r' j ≠ 0) : r = r' := by
    have h := hthin _ (fun l => grid hc (l,j)) (grid_prod_col hc (by decide) s j)
    rw [ZMod.card] at h
    have hsize : weight (fun l => F l j) ≤ 1 := by
      change 2 * weight (fun l => F l j) ≤ 3 at h
      omega
    exact card_le_one.mp hsize r (mem_filter.mpr ⟨mem_univ _, hr⟩) r'
      (mem_filter.mpr ⟨mem_univ _, hr'⟩)
  obtain ⟨w, u, a, c, hw, hu', hsize, hfreq⟩ := slices hc V f hsym heq hcol
  refine transfer hp hd w u hw hu' F ?_ ?_ hcol a c hsize hfreq
  · obtain ⟨⟨r,j⟩, rfl⟩ := (grid hc).surjective b
    exact ⟨r,j,hb⟩
  · intro r k hk
    have h := hthin _ _ (grid_prod_block hc (by omega) s r k hk)
    rw [ZMod.card] at h
    exact h

end A36.ThreePrime
