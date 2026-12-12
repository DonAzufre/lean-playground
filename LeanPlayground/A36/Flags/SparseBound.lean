module

public import LeanPlayground.A36.Flags.OrbitEnergy
public import LeanPlayground.A36.Flags.Galois
public import LeanPlayground.A36.Flags.Plain
import Mathlib.Tactic.Linarith

/-! # Dimension under the half-density condition along cosets -/

@[expose] public section

namespace A36.Flags

open Finset ThreePrime

variable {n : ℕ} [NeZero n]

private theorem conjugate_trace {ι : Type} [Fintype ι] (S T : Finset (ZMod n))
    (f : ι → ZMod n → ℂ) (hli : LinearIndependent ℂ f)
    (hs : ∀ i j, f i j ≠ 0 → j ∈ S) (ht : ∀ i j, transform (f i) j ≠ 0 → j ∈ T)
    (u : (ZMod n)ˣ) :
    ((n:ℝ)-T.card/2)^2 * Fintype.card ι ≤ (S.card:ℝ)*((T.card:ℝ)-T.card/2)^2 +
      ∑ x ∈ S, ∑ y ∈ S, if x = y then (0:ℝ) else
        ‖∑ k ∈ twist u T, character (k*(x-y))‖ ^ 2 := by
  obtain ⟨σ,hσ⟩ := galois_map u
  let g (i : ι) (j : ZMod n) := σ.symm (f i j)
  have hg : LinearIndependent ℂ g := by
    refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
    have h : ∑ j, σ (c j) • f j = 0 := by
      funext x
      have h' := congrArg σ (congrFun hc x)
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, map_sum,
        map_mul, g, RingEquiv.apply_symm_apply, map_zero] using h'
    exact σ.injective (((Fintype.linearIndependent_iff.mp hli) _ h i).trans (map_zero σ).symm)
  have hgS (i j) (hj : j ∉ S) : g i j = 0 := by simp [g, not_ne_iff.mp (mt (hs i j) hj)]
  have hgT (i j) (hj : j ∉ twist u T) : transform (g i) j = 0 := by
    apply σ.injective
    rw [map_zero, show σ (transform (g i) j) = _ from hσ (f i) j]
    exact not_ne_iff.mp (mt (ht i _) fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩))
  simpa only [card_twist] using plain S (twist u T) g hg hgS hgT ((T.card:ℝ)/2)

/-- No reflection hypothesis is needed on the functions or the supports.
The diagonal shift by half the size of the Fourier support minimizes the
resulting upper bound on the dimension. -/
theorem sparse_bound {ι : Type} [Fintype ι] (ho : Odd n) (S T : Finset (ZMod n))
    (hS : ∀ (p d : ℕ) [NeZero p], 1 < p → d * p = n → ∀ i : ZMod n,
      2 * #{j : ZMod p | i + (d : ZMod n) * (j.val : ZMod n) ∈ S} ≤ p)
    (f : ι → ZMod n → ℂ) (hli : LinearIndependent ℂ f)
    (hs : ∀ i j, f i j ≠ 0 → j ∈ S) (ht : ∀ i j, transform (f i) j ≠ 0 → j ∈ T) :
    (2*n - T.card : ℝ)*Fintype.card ι ≤ (S.card:ℝ)*T.card := by
  have h := sum_le_sum (s := univ) fun u _ => conjugate_trace S T f hli hs ht u
  rw [sum_add_distrib, sum_const, sum_const, card_univ, ZMod.card_units_eq_totient,
    nsmul_eq_mul, nsmul_eq_mul] at h
  have hpos : (0:ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have ht' : (T.card:ℝ) ≤ n := by exact_mod_cast (card_le_univ T).trans_eq (ZMod.card _)
  have he := orbit_energy ho S T hS
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr
    (Nat.totient_pos.mpr (NeZero.pos n)))
  apply le_of_mul_le_mul_left _ (show 0 < 2*(n:ℝ) - T.card by linarith)
  linarith only [he,h]

end A36.Flags
