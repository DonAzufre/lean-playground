module

public import LeanPlayground.A36.CycleGraph
public import LeanPlayground.A36.ThreePrime.Leading
public import Diaz.LindemannWeierstrass

/-! # Individual probabilities at algebraic times

Collect repeated exponents before applying Lindemann–Weierstrass.
An algebraic value of a finite exponential sum with algebraic
coefficients and exponents forces all its nonconstant coefficients
to vanish. Applied to the probability, this forces its value at
time zero. For a return, a nonzero gap has a positive coefficient.
For any other site, a zero probability would force a zero amplitude,
whose top eigenvalue has just one summand.
-/

@[expose] public section

namespace A36

open Finset Complex

private theorem collect_exp {ι : Type} [Fintype ι] (u v : ι → ℂ)
    (hu : ∀ i, IsIntegral ℚ (u i)) (hv : ∀ i, IsIntegral ℚ (v i))
    (he : ∑ i, v i * exp (u i) = 0) (x : ℂ) :
    ∑ i : ι with u i = x, v i = 0 := by
  classical
  let S := univ.image u
  let f : ι → S := fun i => ⟨u i, mem_image_of_mem _ (mem_univ _)⟩
  let c (j : S) := ∑ i with f i = j, v i
  have hu' (j : S) : IsIntegral ℚ (j : ℂ) := by
    obtain ⟨i, _, hi⟩ := mem_image.mp j.property
    exact hi ▸ hu i
  have hv' (j : S) : IsIntegral ℚ (c j) := IsIntegral.sum _ (fun i _ => hv i)
  have he' : ∑ j : S, c j * exp j = 0 := by
    rw [← he, ← sum_fiberwise univ f]
    refine sum_congr rfl fun j _ => ?_
    unfold c
    rw [Finset.sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [show u i = j from congrArg Subtype.val (mem_filter.mp hi).2]
  have hc := linearIndependent_exp' (fun j : S => (j : ℂ)) hu' Subtype.val_injective c hv' he'
  by_cases hx : x ∈ S
  · simpa only [c, f, Subtype.mk.injEq, Pi.zero_apply] using congrFun hc ⟨x, hx⟩
  · apply sum_eq_zero
    intro i hi
    exact (hx (mem_image.mpr ⟨i, mem_univ _, (mem_filter.mp hi).2⟩)).elim

private theorem algebraic_sum {ι : Type} [Fintype ι] (u v : ι → ℂ)
    (hu : ∀ i, IsIntegral ℚ (u i)) (hv : ∀ i, IsIntegral ℚ (v i))
    (h : IsIntegral ℚ (∑ i, v i * exp (u i))) :
    (∑ i, v i * exp (u i)) = ∑ i, v i ∧
      ∀ x : ℂ, x ≠ 0 → ∑ i with u i = x, v i = 0 := by
  classical
  let a := ∑ i, v i * exp (u i)
  let U : Option ι → ℂ := fun i => i.elim 0 u
  let V : Option ι → ℂ := fun i => i.elim (-a) v
  have hU (i) : IsIntegral ℚ (U i) := by cases i with
    | none => exact isIntegral_zero
    | some i => exact hu i
  have hV (i) : IsIntegral ℚ (V i) := by cases i with
    | none => exact h.neg
    | some i => exact hv i
  have he : ∑ i, V i * exp (U i) = 0 := by simp [Fintype.sum_option, V, U, a]
  have hc := collect_exp U V hU hV he
  constructor
  · have hh : ∑ i, V i = 0 := by
      rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.image U) (g := U)
        (fun i hi => mem_image_of_mem _ hi)]
      exact sum_eq_zero (fun x _ => hc x)
    simpa [Fintype.sum_option, V, a, neg_add_eq_zero] using hh
  · intro x hx
    simpa [sum_filter, Fintype.sum_option, U, V, Ne.symm hx] using! hc x

variable {n : ℕ} [NeZero n]

private theorem char_integral (k : ZMod n) : IsIntegral ℚ (character k) :=
  IsIntegral.of_pow (NeZero.pos n) (by rw [ThreePrime.char_power]; exact isIntegral_one)

private noncomputable def exponentAt (t : ℝ) (k : ZMod n) : ℂ := ↑(t * eigenvalue k) * I

private theorem exponent_integral {t : ℝ} (ht : IsAlgebraic ℚ t) (k : ZMod n) :
    IsIntegral ℚ (exponentAt t k) := by
  have ht' : IsIntegral ℚ (t : ℂ) := isAlgebraic_iff_isIntegral.mp (ht.algebraMap (A := ℂ))
  rw [exponentAt, ofReal_mul, eigenvalue_eq]
  exact (ht'.mul ((char_integral _).add (char_integral _))).mul
    (IsIntegral.of_pow (by decide : 0 < 2) (by rw [I_sq]; exact isIntegral_one.neg))

private theorem top_unique {t : ℝ} (ht : t ≠ 0) (k : ZMod n) :
    exponentAt t k = exponentAt t (0 : ZMod n) ↔ k = 0 := by
  constructor
  · intro hk
    simp only [exponentAt, ofReal_mul, eigenvalue_eq, neg_zero, AddChar.map_zero_eq_one] at hk
    have he := mul_left_cancel₀ (ofReal_ne_zero.mpr ht) (mul_right_cancel₀ I_ne_zero hk)
    have h := congrArg (fun x => x * character k) he
    simp only [add_mul, ← AddChar.map_add_eq_mul (character (n := n)) (-k) k,
      neg_add_cancel, AddChar.map_zero_eq_one, one_mul] at h
    apply (character_eq_one_iff k).mp
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := 2)
    linear_combination h
  · rintro rfl; rfl

/-- At a nonzero algebraic time no entry of the transition matrix vanishes.
The eigenvalue 2 occurs just once. -/
theorem transition_ne_zero_of_algebraic {t : ℝ} (ht : IsAlgebraic ℚ t) (ht0 : t ≠ 0)
    (i j : ZMod n) : transition n t i j ≠ 0 := by
  classical
  let u := exponentAt (n := n) t
  let v := fun k => character ((i-j) * k)
  intro h
  rw [transition_apply, amplitude, div_eq_zero_iff] at h
  have he : ∑ k, v k * exp (u k) = 0 := by
    simpa only [v, u, exponentAt, phase, mul_comm (character _)] using
      h.resolve_right (Nat.cast_ne_zero.mpr (NeZero.ne n))
  have hc := collect_exp u v (exponent_integral ht) (fun _ => char_integral _) he (u 0)
  simp [u, v, top_unique ht0, sum_filter] at hc

/-- Every individual transition probability is transcendental at every
nonzero real algebraic time, for cycles of every size at least three. -/
theorem transcendental_probability (hn : 3 ≤ n) {t : ℝ} (ht : IsAlgebraic ℚ t)
    (ht0 : t ≠ 0) (i j : ZMod n) : Transcendental ℚ (‖transition n t i j‖ ^ 2) := by
  classical
  intro h
  let u (a : ZMod n × ZMod n) := exponentAt t (a.2 + a.1) - exponentAt t a.2
  let v (a : ZMod n × ZMod n) := character ((i-j) * a.1)
  have hsum : ∑ a, v a * exp (u a) =
      ((‖transition n t i j‖ ^ 2 : ℝ) : ℂ) * (n : ℂ) ^ 2 := by
    rw [transition_apply, probability_eq_sum (norm_phase t),
      div_mul_cancel₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n))),
      Fintype.sum_prod_type]
    simp only [u, v, exp_sub, exponentAt, correlation, phase, Finset.sum_mul,
      mul_comm (character _)]
  have ha : IsIntegral ℚ (∑ a, v a * exp (u a)) := by
    rw [hsum]
    exact (isAlgebraic_iff_isIntegral.mp (h.algebraMap (A := ℂ))).mul
      ((isIntegral_natCast n).pow 2)
  obtain ⟨htotal, hgap⟩ := algebraic_sum u v
    (fun a => (exponent_integral ht _).sub (exponent_integral ht _)) (fun _ => char_integral _) ha
  by_cases hij : i = j
  · subst i
    let q : ZMod n × ZMod n := (1,0)
    have h1 : (1 : ZMod n) ≠ 0 := by
      simpa only [Nat.cast_one] using
        (mt (ZMod.natCast_eq_zero_iff 1 n).mp (Nat.not_dvd_of_pos_of_lt Nat.one_pos (by omega)))
    have hne : u q ≠ 0 := by simpa [u, q, sub_eq_zero, top_unique ht0] using h1
    have hg := hgap _ hne
    have hp : 0 < #{a | u a = u q} := card_pos.mpr ⟨q, by simp⟩
    simp [v, hp.ne'] at hg
  · have hz : ∑ a, v a = 0 := by
      rw [Fintype.sum_prod_type]
      simp only [v, sum_const, card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum,
        mul_comm (i-j), sum_character, ite_eq_right (sub_ne_zero.mpr hij), mul_zero]
    rw [hsum, hz] at htotal
    have hn' := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0)
    have he := ofReal_eq_zero.mp ((mul_eq_zero.mp htotal).resolve_right hn')
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (transition_ne_zero_of_algebraic ht ht0 i j)) he

/-- Standard graph formulation of the restriction on algebraic times. -/
theorem cycleGraph_transcendental_probability {m : ℕ} (hm : 3 ≤ m) {t : ℝ}
    (ht : IsAlgebraic ℚ t) (ht0 : t ≠ 0) (i j : Fin m) :
    Transcendental ℚ (‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (SimpleGraph.cycleGraph m).adjMatrix ℂ) i j‖ ^ 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [adjacency_cycleGraph]
  exact transcendental_probability (n := d + 3) hm ht ht0 i j

end A36
