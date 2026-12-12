module

public import LeanPlayground.A36.Cycle21.Elimination
public import LeanPlayground.A36.Patterns.Fifteen
public import LeanPlayground.A36.Patterns.Algebraicity
public import LeanPlayground.A36.PrimePower.Algebraicity
public import LeanPlayground.A36.Fourier
public import LeanPlayground.A36.Spectrum
public import Mathlib.Algebra.IsPrimePow

/-! # From uniform mixing to algebraic phase vectors -/

@[expose] public section

namespace A36

open Finset

/-- A finite support elimination in a chosen characteristic suffices. -/
theorem algebraic_of_patterns (p : ℕ) [Fact p.Prime] {n : ℕ} [NeZero n] (D : List ℕ)
    (hne : D ≠ []) (hd : ∀ d ∈ D, 0 < d ∧ d < n ∧ (n / d) * d = n)
    (he : ∀ V : ValuationSubring ℂ, CharP (IsLocalRing.ResidueField V) p →
      Patterns.Eliminates n D (IsLocalRing.ResidueField V))
    (t : ℝ) (hu : Uniform (phase (n := n) t)) (i : ZMod n) : IsAlgebraic ℚ (phase t i) := by
  refine Patterns.algebraic p D hne (fun d h => ⟨(hd d h).1, (hd d h).2.2⟩) he _
    (phase_ne_zero t) (phase_neg t) ?_ ((uniform_iff (norm_phase t)).mp hu) i
  intro d h r _
  obtain ⟨hpos, hlt, hmul⟩ := hd d h
  simp only [Nat.cast_add, Nat.cast_mul]
  apply phase_prod
  · exact mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt hpos hlt)
  · rw [← Nat.cast_mul, hmul, ZMod.natCast_self]

theorem algebraic_of_uniform_fifteen (t : ℝ)
    (hu : Uniform (phase (n := 15) t)) (i : ZMod 15) : IsAlgebraic ℚ (phase t i) :=
  algebraic_of_patterns 2 [3, 5] (by decide) (by decide)
    (fun _ _ s hs => (Patterns.no_survivor_fifteen s hs).elim) t hu i

theorem algebraic_of_uniform_twentyOne (t : ℝ)
    (hu : Uniform (phase (n := 21) t)) (i : ZMod 21) : IsAlgebraic ℚ (phase t i) :=
  algebraic_of_patterns 2 [3, 7] (by decide) (by decide) (fun _ _ => Cycle21.eliminate) t hu i

private theorem algebraic_step {d p : ℕ} [NeZero (d * p)] (hp : p.Prime)
    (hd : ∃ k : ℕ, d = p ^ k) (t : ℝ) (hu : Uniform (phase (n := d * p) t))
    (i : ZMod (d * p)) : IsAlgebraic ℚ (phase t i) := by
  have : Fact p.Prime := ⟨hp⟩
  have hdpos : 0 < d := Nat.pos_of_ne_zero fun he =>
    NeZero.ne (d * p) (by rw [he, zero_mul])
  have hstep : (d : ZMod (d * p)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hdpos (by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hdpos)
  refine PrimePower.algebraic hd _ (phase_ne_zero t) (phase_neg t) ?_
    ((uniform_iff (norm_phase t)).mp hu) i
  intro r _
  simp only [Nat.cast_add, Nat.cast_mul]
  apply phase_prod _ _ _ _ hstep
  rw [← Nat.cast_mul, Nat.mul_comm p d, ZMod.natCast_self]

theorem algebraic_of_uniform_primePow {n : ℕ} [NeZero n] (h : IsPrimePow n) (t : ℝ)
    (hu : Uniform (phase (n := n) t)) (i : ZMod n) : IsAlgebraic ℚ (phase t i) := by
  obtain ⟨p, k, hp, hk⟩ := (isPrimePow_iff_pow_succ n).mp h
  rw [pow_succ] at hk
  subst n
  exact algebraic_step (Nat.prime_iff.mpr hp) ⟨k, rfl⟩ t hu i

end A36
