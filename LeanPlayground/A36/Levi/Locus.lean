module

public import LeanPlayground.A36.Levi.Fields
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Finite equations for the algebraic locus

The ideal of relations is finitely generated. If a polynomial vector
field preserves the ideal, applying it to the generators produces a
matrix of polynomial multiples of those same generators.
-/

@[expose] public noncomputable section

namespace A36.Levi

open MvPolynomial Finset

variable {ι : Type}

/-- Common zero set of the polynomial relations at `z`. -/
def locus (z : ι → ℂ) : Set (ι → ℂ) :=
  {x | ∀ P ∈ ideal z, aeval x P = 0}

theorem mem_locus (z : ι → ℂ) : z ∈ locus z :=
  fun _ h => mem_ideal.mp h

variable [Fintype ι]

/-- A finite list of polynomial relations determining the ideal. -/
theorem generators (z : ι → ℂ) :
    ∃ (d : ℕ) (P : Fin d → MvPolynomial ι Coeff), Ideal.span (Set.range P) = ideal z :=
  Submodule.fg_iff_exists_fin_generating_family.mp (ideal z).fg_of_isNoetherianRing

omit [Fintype ι] in
/-- The same list suffices to test membership in the zero locus. -/
theorem locus_iff {z x : ι → ℂ} {d : ℕ} {P : Fin d → MvPolynomial ι Coeff}
    (hP : Ideal.span (Set.range P) = ideal z) :
    x ∈ locus z ↔ ∀ i, aeval x (P i) = 0 := by
  constructor
  · intro h i
    exact h _ (hP ▸ Ideal.subset_span (Set.mem_range_self i))
  · intro h Q hQ
    rw [← hP] at hQ
    obtain ⟨c,rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hQ
    simp only [map_sum, map_mul, h, mul_zero, sum_const_zero]

/-- A family of tangent fields induces one polynomial matrix per field
on the generators of the ideal. -/
theorem relations {r d : ℕ} (V : Fin r → ι → MvPolynomial ι Coeff)
    {z : ι → ℂ} {P : Fin d → MvPolynomial ι Coeff}
    (h : ∀ i Q, Q ∈ ideal z → (∑ j, V i j * pderiv j Q) ∈ ideal z)
    (hP : Ideal.span (Set.range P) = ideal z) :
    ∃ A : Fin r → Fin d → Fin d → MvPolynomial ι Coeff,
      ∀ i k, ∑ j, V i j * pderiv j (P k) = ∑ l, A i k l * P l := by
  have hh (i k) : (∑ j, V i j * pderiv j (P k)) ∈ Ideal.span (Set.range P) := by
    rw [hP]
    apply h
    rw [← hP]
    exact Ideal.subset_span (Set.mem_range_self k)
  choose A hA using fun i k => Ideal.mem_span_range_iff_exists_fun.mp (hh i k)
  exact ⟨A, fun i k => (hA i k).symm⟩

end A36.Levi
