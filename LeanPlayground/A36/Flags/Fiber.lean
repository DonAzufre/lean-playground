module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.FiniteType
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Transcendence degree after imposing one equation

Noether normalization embeds a polynomial ring in the original domain.
The contraction of a prime minimal over one equation has height at most
one by going down. A nonzero such contraction is principal. Omitting a
variable of its generator leaves all remaining variables independent.
-/

@[expose] public section

namespace A36.Flags

open MvPolynomial

private theorem omit_variable {s : ℕ} (Q : Ideal (MvPolynomial (Fin (s+1)) ℚ))
    [Q.IsPrime] (hQ : Q.height ≤ 1) :
    ∃ i : Fin (s+1), ∀ f : MvPolynomial (Fin s) ℚ,
      rename i.succAbove f ∈ Q → f = 0 := by
  by_cases hz : Q = ⊥
  · refine ⟨0, fun f hf => rename_injective _ (Fin.succAbove_right_injective (p := 0)) ?_⟩
    simpa [hz] using hf
  have h1 : Q.height = 1 := hQ.antisymm
    (Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp hz))
  obtain ⟨g, hg⟩ := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one h1
  have hg0 : g ≠ 0 := fun h => hz (by simp [hg, h])
  have hgn : g.vars.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, vars_eq_empty_iff_eq_C]
    intro h
    have hc : g.coeff 0 ≠ 0 := fun h0 => hg0 (by rw [h, h0, map_zero])
    have hu : IsUnit g := h.symm ▸ (isUnit_iff_ne_zero.mpr hc).map C
    exact ‹Q.IsPrime›.ne_top (hg.trans (Ideal.span_singleton_eq_top.mpr hu))
  obtain ⟨i, hi⟩ := hgn
  refine ⟨i, fun f hf => ?_⟩
  rw [hg, Ideal.mem_span_singleton] at hf
  obtain ⟨a, ha⟩ := hf
  apply rename_injective _ (Fin.succAbove_right_injective (p := i))
  rw [map_zero]
  by_contra hne
  have ha0 : a ≠ 0 := fun h => hne (by rw [ha, h, mul_zero])
  have hi' : i ∈ (rename i.succAbove f).vars := by
    rw [ha, mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq hg0 ha0]
    exact (Nat.add_pos_left (Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hi)) _).ne'
  obtain ⟨j, _, hj⟩ := mem_vars_rename _ _ hi'
  exact i.succAbove_ne j hj

/-- An affine domain of transcendence degree at least `r + 1` has a prime
over any nonunit with quotient of transcendence degree at least `r`. -/
theorem fiber {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A] [Algebra.FiniteType ℚ A]
    {r : ℕ} (h : (r : Cardinal) + 1 ≤ Algebra.trdeg ℚ A) (a : A) (ha : ¬ IsUnit a) :
    ∃ P : Ideal A, P.IsPrime ∧ a ∈ P ∧ (r : Cardinal) ≤ Algebra.trdeg ℚ (A ⧸ P) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℚ A
  obtain ⟨⟨P, hP⟩⟩ := Ideal.nonempty_minimalPrimes (mt Ideal.span_singleton_eq_top.mp ha)
  have : P.IsPrime := hP.isPrime
  refine ⟨P, hP.isPrime, hP.le (Ideal.subset_span rfl), ?_⟩
  have hht := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg ℚ A
  let B := MvPolynomial (Fin s) ℚ
  let : Algebra B A := g.toRingHom.toAlgebra
  have : FaithfulSMul B A := (faithfulSMul_iff_algebraMap_injective B A).mpr hinj
  have : Algebra.IsIntegral B A := ⟨hint⟩
  have hs : r + 1 ≤ s := by
    rw [← trdeg_add_eq ℚ B, show Algebra.trdeg B A = 0 from trdeg_eq_zero, add_zero] at h
    simpa [B] using h
  have hq : (P.under B).height ≤ 1 := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (P.under B) P] at hht
    exact le_trans le_self_add hht
  cases s with
  | zero => omega
  | succ s =>
    obtain ⟨i, hi⟩ := omit_variable _ hq
    let F := ((Ideal.Quotient.mkₐ ℚ P).comp g).comp (rename i.succAbove)
    have hF : Function.Injective F := by
      rw [injective_iff_map_eq_zero]
      intro f hf
      apply hi
      change g (rename i.succAbove f) ∈ P
      exact Ideal.Quotient.eq_zero_iff_mem.mp hf
    have ht := trdeg_le_of_injective F hF
    exact le_trans (Nat.cast_le.mpr (show r ≤ s by omega)) (by simpa using ht)

end A36.Flags
