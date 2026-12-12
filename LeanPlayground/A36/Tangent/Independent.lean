module

public import LeanPlayground.A36.Tangent.Equations
public import LeanPlayground.A36.Tangent.Fold

/-! # Independent tangent directions on the folded path

The phase product is one, so a nonzero constant vector cannot be a
linear combination of relative derivatives. Add that extra vector before
applying the dimension bound for an isotropic family.
-/

@[expose] public section

namespace A36.Tangent

open Finset

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]

/-- A constant vector and one relative derivative for each prescribed phase. -/
noncomputable def directions (z : ZMod n → ℂ) (D : ι → Derivation ℚ ℂ ℂ) :
    Option ι → ZMod n → ℂ
  | none => 1
  | some k => velocity (D k) z

omit [Fintype ι] in
theorem dir_even (t : ℝ) (D : ι → Derivation ℚ ℂ ℂ) (k : Option ι) (i : ZMod n) :
    directions (phase t) D k (-i) = directions (phase t) D k i := by
  cases k <;> simp [directions, velocity, phase_neg]

omit [Fintype ι] in
theorem dir_compatible (t : ℝ) (hu : Uniform (phase (n := n) t))
    (D : ι → Derivation ℚ ℂ ℂ) (k : Option ι) :
    Compatible (phase (n := n) t) (directions (phase t) D k) := by
  cases k with
  | none => exact compatible_one _
  | some k => exact compatible_velocity (norm_phase t) hu (D k)

/-- The diagonal derivative values give an identity matrix when
restricted to the selected coordinates. -/
theorem independent [DecidableEq ι] (hn : Odd n) (hs : 1 < n) (t : ℝ) (s : ι → ZMod n)
    (D : ι → Derivation ℚ ℂ ℂ)
    (hD : ∀ i j, velocity (D i) (phase t) (s j) = if i = j then 1 else 0) :
    LinearIndependent ℂ (fun k (i : Fin (n/2 + 1)) =>
      directions (phase (n := n) t) D k (i.val : ZMod n)) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
  let y (i : ZMod n) := ∑ k, g k * directions (phase t) D k i
  have hy : y = 0 := by
    refine even_zero hn y (fun i => ?_) ?_
    · simp only [y, dir_even]
    intro j hj
    let ev : (Fin (n/2 + 1) → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj ⟨j,hj⟩
    have h := congrArg ev hg
    rw [map_sum, map_zero] at h
    simp only [map_smul, smul_eq_mul] at h
    exact h
  have h (j : ZMod n) : g none + ∑ k, g (some k) * velocity (D k) (phase t) j = 0 := by
    have := congrFun hy j
    simpa only [y, Fintype.sum_option, directions, Pi.one_apply, mul_one, Pi.zero_apply] using this
  have hn0 : g none = 0 := by
    have hsum := sum_eq_zero (s := univ) fun i _ => h i
    rw [sum_add_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, sum_comm] at hsum
    simp only [← mul_sum, velocity_sum hs, mul_zero, sum_const_zero, add_zero] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr (NeZero.ne n))
  rintro (_ | j)
  · exact hn0
  simpa [hn0, hD] using h (s j)

omit [Fintype ι] in
theorem dir_isotropic (hn : Odd n) (t : ℝ) (hu : Uniform (phase (n := n) t))
    (D : ι → Derivation ℚ ℂ ℂ) (k l : Option ι) :
    path (n/2+1) (coeff (phase (n := n) t))
      (fun i => directions (phase (n := n) t) D k ↑i)
      (fun i => directions (phase (n := n) t) D l ↑i) = 0 :=
  fold hn _ _ _ (phase_neg t) (dir_even t D k) (dir_even t D l)
    (alternating (dir_compatible t hu D k) (dir_compatible t hu D l) 1)

end A36.Tangent
