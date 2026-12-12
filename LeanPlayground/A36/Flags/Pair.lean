module

public import LeanPlayground.A36.Flags.Dimension
public import LeanPlayground.A36.Flags.Extremes
public import LeanPlayground.A36.Flags.SecondSlice
import Mathlib.Tactic.Linarith

/-!
# Dimension and second moments at both extrema

The two Fourier supports are disjoint. At most one can exceed the
collapse threshold on the central slice, so the rounding correction
for both dimensions together is at most one.
-/

@[expose] public section

namespace A36.Flags

open Finset

variable {m d p : ℕ} [NeZero m] [NeZero p] [NeZero (d*p)] [Fact p.Prime]

private theorem band_dimension (hm : Odd m) (hp : Odd p)
    (hd : ∃ k : ℕ, d = p ^ k) (hc : m.Coprime (d*p))
    {S T : Finset (ZMod (m*(d*p)))} {a : ℕ} (hS : Band S T a) :
    2 * a ≤ (∑ l, (slice hc T l - d*(p+1)/2)) +
      (if d*(p+1)/2 < slice hc T 0 then 1 else 0) := by
  obtain ⟨f,hli,he,hfs,hft⟩ := hS.space
  have hs := hS.sparse p (m*d) (Fact.out : p.Prime).one_lt (Nat.mul_assoc _ _ _)
  simpa only [Fintype.card_fin] using dimension hm hp hd hc S T hS.even hs f hli he hfs hft

omit [NeZero p] [Fact p.Prime] in
private theorem combine {a b u v : ℕ} {x y : ℝ} (hp : 1 < (p : ℝ))
    (h : 2 * (a+b) ≤ u+v+1)
    (hx : (2:ℝ) * p * u ≤ (p-1 : ℝ) * x)
    (hy : (2:ℝ) * p * v ≤ (p-1 : ℝ) * y) :
    ((2:ℝ)*(a+b)-1)*(2*p/(p-1:ℝ)) ≤ x+y := by
  have h' : (2:ℝ) * (a+b) ≤ (u:ℝ)+v+1 := by exact_mod_cast h
  rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hp)]
  have hb := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr h')
    (show 0 ≤ (2:ℝ) * p by positivity)
  linarith only [hb, hx, hy]

/-- A joint second-moment bound for two bands with disjoint Fourier supports. -/
theorem pair_bound (hm : Odd m) (hp : Odd p) (hd : ∃ k : ℕ, d = p ^ k)
    (hc : m.Coprime (d*p)) {S T U V : Finset (ZMod (m*(d*p)))} {a b : ℕ}
    (hS : Band S T a) (hU : Band U V b) (hTU : Disjoint T V) :
    ((2:ℝ)*(a+b)-1)*(2*p/(p-1:ℝ)) ≤ second (d*p) T + second (d*p) V := by
  have ht := band_dimension hm hp hd hc hS
  have hv := band_dimension hm hp hd hc hU
  have hz := central hc T V hTU
  have hp' : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h₁ := excess_second hc hp T
  have h₂ := excess_second hc hp V
  rw [← Nat.cast_sum] at h₁ h₂
  exact combine hp' (by omega) h₁ h₂

end A36.Flags
