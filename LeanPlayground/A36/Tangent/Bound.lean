module

public import LeanPlayground.A36.Tangent.Independent

/-! # A dimension bound that also handles vanishing edge weights

If the two phases on an edge have equal squares, every relative
derivative agrees at its endpoints. The alternating term vanishes
regardless of the edge weight. We may replace all such weights by one.
-/

@[expose] public section

namespace A36.Tangent

open Finset

variable {n : ℕ} [NeZero n] {ι : Type}

omit [NeZero n] in
private theorem eq_velocity (z : ZMod n → ℂ) (D : Derivation ℚ ℂ ℂ)
    (a b : ZMod n) (h : z a ^ 2 = z b ^ 2) :
    velocity D z a = velocity D z b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e | e
  · simp [velocity, e]
  · simp [velocity, e]

omit [NeZero n] in
private theorem edge (z : ZMod n → ℂ) (hz : ∀ j, z j ≠ 0)
    (D : ι → Derivation ℚ ℂ ℂ) (k : Option ι) (i : ℕ)
    (h : coeff z i = 0) :
    directions z D k ↑i = directions z D k ↑(i+1 : ℕ) := by
  cases k with
  | none => rfl
  | some k =>
    rw [coeff, sub_eq_zero, div_eq_div_iff (hz _) (hz _), ← sq, ← sq] at h
    exact eq_velocity z _ _ _ h.symm

noncomputable def fullCoeff (z : ZMod n → ℂ) (i : ℕ) : ℂ :=
  if coeff z i = 0 then 1 else coeff z i

omit [NeZero n] in
theorem fullCoeff_ne (z : ZMod n → ℂ) (i : ℕ) : fullCoeff z i ≠ 0 := by
  unfold fullCoeff
  split <;> simp_all

theorem full_isotropic (hn : Odd n) (t : ℝ) (hu : Uniform (phase (n := n) t))
    (D : ι → Derivation ℚ ℂ ℂ) (k l : Option ι) :
    path (n/2+1) (fullCoeff (phase (n := n) t))
      (fun i => directions (phase (n := n) t) D k ↑i)
      (fun i => directions (phase (n := n) t) D l ↑i) = 0 := by
  refine Eq.trans ?_ (dir_isotropic hn t hu D k l)
  refine sum_congr rfl fun i _ => ?_
  rw [fullCoeff]
  split
  · rename_i he
    simp only [edge _ (phase_ne_zero t) D k i he, edge _ (phase_ne_zero t) D l i he,
      sub_self, mul_zero, mul_zero]
  · rfl

/-- An isotropic family on a path of N vertices with all coefficients
nonzero has at most ⌈N/2⌉ members. -/
theorem path_bound_full [Fintype ι] (N : ℕ) (c : ℕ → ℂ) (f : ι → ℕ → ℂ)
    (hc : ∀ i, c i ≠ 0)
    (hf : LinearIndependent ℂ (fun k (i : Fin N) => f k i))
    (hp : ∀ k l, path N c (f k) (f l) = 0) : Fintype.card ι ≤ (N+1)/2 := by
  rcases Nat.even_or_odd N with ⟨m, hm⟩|h
  · rw [← two_mul] at hm
    subst N
    have := path_bound_even c f (fun i _ => hc i) hf hp
    omega
  · have h1 := Nat.odd_iff.mp h
    have := path_bound c f (fun i _ _ _ he => False.elim (hc i he)) hf hp
    omega

theorem dimension_bound [Fintype ι] [DecidableEq ι] (hn : Odd n) (hs : 1 < n)
    (t : ℝ) (hu : Uniform (phase (n := n) t)) (s : ι → ZMod n)
    (D : ι → Derivation ℚ ℂ ℂ)
    (hD : ∀ i j, velocity (D i) (phase t) (s j) = if i = j then 1 else 0) :
    4 * Fintype.card ι < n := by
  have h := path_bound_full (n/2+1) (fullCoeff (phase (n := n) t))
    (fun k i => directions (phase (n := n) t) D k ↑i) (fullCoeff_ne _)
    (independent hn hs t s D hD) (full_isotropic hn t hu D)
  rw [Fintype.card_option] at h
  have := Nat.odd_iff.mp hn
  omega

end A36.Tangent
