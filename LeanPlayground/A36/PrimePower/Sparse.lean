module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.RingDivision

/-!
# Sparse polynomials in positive characteristic

In characteristic `p`, a nonzero polynomial of degree below `p` with at most
`m` terms cannot have a root of multiplicity `m` at one. Applying this bound
to the exponents in each residue class modulo `d` controls divisibility by
`(X ^ d - 1) ^ m`. The second step works for every positive `d`.
-/

@[expose] public section

namespace A36.PrimePower

open Polynomial Finset

variable {K : Type*} [Field K] {p d m : ℕ}

/-- The Euler operator minus `i` times the identity kills the term of degree `i`. -/
private lemma coeff_euler_sub (f : K[X]) (i j : ℕ) :
    (X * derivative f - f * (i : K[X])).coeff j =
      f.coeff j * ((j : K) - (i : K)) := by
  rw [coeff_sub, coeff_mul_natCast, mul_sub]
  cases j with
  | zero => rw [coeff_X_mul_zero, Nat.cast_zero, mul_zero]
  | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]

/-- Distinct exponents below the characteristic remain distinct in the field. -/
private lemma sparse_at_one [CharP K p] {f : K[X]}
    (hdeg : ∀ i ∈ f.support, i < p) (hs : f.support.card ≤ m)
    (hdiv : (X - 1) ^ m ∣ f) : f = 0 := by
  induction m generalizing f with
  | zero =>
    by_contra h
    exact (card_pos.mpr (support_nonempty.mpr h)).not_ge hs
  | succ m ih =>
    by_contra h
    obtain ⟨i, hi⟩ := support_nonempty.mpr h
    let g := X * derivative f - f * (i : K[X])
    have hg : g.support ⊆ f.support.erase i := by
      intro j hj
      dsimp only [g] at hj
      rw [mem_support_iff, coeff_euler_sub] at hj
      refine mem_erase.mpr ⟨?_, mem_support_iff.mpr (left_ne_zero_of_mul hj)⟩
      rintro rfl
      exact hj (by rw [sub_self, mul_zero])
    have hcard : g.support.card ≤ m := by
      have hlt := (card_le_card hg).trans_lt (card_erase_lt_of_mem hi)
      exact Nat.le_of_lt_succ (hlt.trans_le hs)
    have hgdiv : (X - 1) ^ m ∣ g := by
      have hder := pow_sub_one_dvd_derivative_of_pow_dvd hdiv
      rw [Nat.add_sub_cancel] at hder
      have hprev := (pow_dvd_pow ((X : K[X]) - 1) (Nat.le_succ m)).trans hdiv
      exact dvd_sub (hder.mul_left _) (hprev.mul_right _)
    have hg0 := ih (fun j hj => hdeg j (mem_erase.mp (hg hj)).2) hcard hgdiv
    have hu : ∀ j ∈ f.support, j = i := by
      intro j hj
      have he : (X * derivative f - f * (i : K[X])).coeff j = 0 := by
        change g.coeff j = 0
        rw [hg0, coeff_zero]
      rw [coeff_euler_sub] at he
      exact CharP.natCast_injOn_Iio K p (hdeg j hj) (hdeg i hi)
        (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mem_support_iff.mp hj)))
    have hev : f.eval 1 = 0 := by
      obtain ⟨a, ha⟩ := hdiv
      rw [ha, eval_mul, eval_pow, eval_sub, eval_X, eval_one, sub_self,
        zero_pow (Nat.succ_ne_zero m), zero_mul]
    rw [eval_eq_sum, sum_def, Finset.sum_eq_single_of_mem i hi
      (fun j hj hji => (hji (hu j hj)).elim), one_pow, mul_one] at hev
    exact mem_support_iff.mp hi hev

/-- Collect the coefficients of a single residue class as a polynomial in `X^d`. -/
private noncomputable def row (d r : ℕ) (f : K[X]) : K[X] :=
  ∑ j ∈ range (f.natDegree + 1), monomial j (f.coeff (r + d * j))

private lemma coeff_row (hd : 0 < d) (r : ℕ) (f : K[X]) (j : ℕ) :
    (row d r f).coeff j = f.coeff (r + d * j) := by
  simp only [row, finsetSum_coeff, coeff_monomial_apply, sum_ite_eq', mem_range,
    not_lt, ite_eq_left_iff]
  intro hj
  apply (coeff_eq_zero_of_natDegree_lt _).symm
  exact (Nat.lt_of_succ_le hj).trans_le
    ((Nat.le_mul_of_pos_left j hd).trans (Nat.le_add_left _ _))

private lemma row_mul (hd : 0 < d) {r : ℕ} (hr : r < d) (f : K[X]) :
    row d r ((X ^ d - 1) * f) = (X - 1) * row d r f := by
  ext j
  rw [coeff_row hd, sub_mul, one_mul, coeff_sub, sub_mul, one_mul, coeff_sub, coeff_row hd]
  cases j with
  | zero =>
    rw [Nat.mul_zero, Nat.add_zero, coeff_X_pow_mul', ite_eq_right hr.not_ge, coeff_X_mul_zero]
  | succ j =>
    rw [Nat.mul_succ, ← Nat.add_assoc, coeff_X_pow_mul, coeff_X_mul, coeff_row hd]

private lemma row_dvd (hd : 0 < d) {r : ℕ} (hr : r < d) {f : K[X]}
    (hdiv : (X ^ d - 1) ^ m ∣ f) : (X - 1) ^ m ∣ row d r f := by
  obtain ⟨g, rfl⟩ := hdiv
  refine ⟨row d r g, ?_⟩
  induction m with
  | zero => rw [pow_zero, one_mul, pow_zero, one_mul]
  | succ m ih => rw [pow_succ', mul_assoc, row_mul hd hr, ih, pow_succ', mul_assoc]

/-- A nonzero polynomial of degree below `d * p` with at most `m` terms in
each residue class modulo `d` cannot be divisible by `(X ^ d - 1) ^ m`. -/
theorem sparse_not_dvd [CharP K p] (hd : 0 < d) {f : K[X]} (hf : f ≠ 0)
    (hdeg : f.natDegree < d * p)
    (hs : ∀ r < d, (f.support.filter fun i => i % d = r).card ≤ m) :
    ¬ (X ^ d - 1) ^ m ∣ f := by
  intro hdiv
  obtain ⟨i, hi⟩ := support_nonempty.mpr hf
  let r := i % d
  have hr : r < d := Nat.mod_lt i hd
  have hmem : ∀ j ∈ (row d r f).support, r + d * j ∈ f.support := by
    intro j hj
    rwa [mem_support_iff, coeff_row hd, ← mem_support_iff] at hj
  have hrowdeg : ∀ j ∈ (row d r f).support, j < p := by
    intro j hj
    have hle := le_natDegree_of_mem_supp _ (hmem j hj)
    exact Nat.lt_of_mul_lt_mul_left (((Nat.le_add_left _ _).trans hle).trans_lt hdeg)
  have hcard : (row d r f).support.card ≤ m := by
    refine le_trans ?_ (hs r hr)
    refine card_le_card_of_injOn (fun j => r + d * j) ?_ ?_
    · intro j hj
      exact mem_filter.mpr ⟨hmem j hj, by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]⟩
    · intro j _ k _ he
      exact Nat.mul_left_cancel hd (Nat.add_left_cancel he)
  have hzero := sparse_at_one hrowdeg hcard (row_dvd hd hr hdiv)
  have hcoeff := coeff_row hd r f (i / d)
  rw [hzero, coeff_zero, show r + d * (i / d) = i from Nat.mod_add_div i d] at hcoeff
  exact mem_support_iff.mp hi hcoeff.symm

/-- A prime power collapses all roots of unity to one in characteristic `p`. -/
private lemma prime_power_sub_one [Fact p.Prime] [CharP K p] (hd : ∃ k : ℕ, d = p ^ k) :
    (X - C (1 : K)) ^ d = X ^ d - 1 := by
  obtain ⟨k, rfl⟩ := hd
  rw [C_1, sub_pow_char_pow, one_pow]

/-- In characteristic `p`, the multiplicity at one is strictly below `d * m`
if `d` is a power of `p` and every row has at most `m` nonzero coefficients. -/
theorem rootMultiplicity_lt_of_sparse [Fact p.Prime] [CharP K p]
    (hd : ∃ k : ℕ, d = p ^ k) {f : K[X]} (hf : f ≠ 0)
    (hdeg : f.natDegree < d * p)
    (hs : ∀ r < d, (f.support.filter fun i => i % d = r).card ≤ m) :
    rootMultiplicity 1 f < d * m := by
  have hpos : 0 < d := by
    obtain ⟨k, rfl⟩ := hd
    exact pow_pos (Fact.out : p.Prime).pos k
  rw [← not_le, le_rootMultiplicity_iff hf, pow_mul, prime_power_sub_one hd]
  exact sparse_not_dvd hpos hf hdeg hs

/-- Two nonzero coefficient vectors with complementary row sparsity cannot
have zero cyclic convolution when the cycle length is a power of `p`. -/
theorem sparse_product_not_dvd [Fact p.Prime] [CharP K p] {l : ℕ}
    (hd : ∃ k : ℕ, d = p ^ k) (hml : m + l ≤ p) {f g : K[X]}
    (hf : f ≠ 0) (hg : g ≠ 0) (hfdeg : f.natDegree < d * p) (hgdeg : g.natDegree < d * p)
    (hfs : ∀ r < d, (f.support.filter fun i => i % d = r).card ≤ m)
    (hgs : ∀ r < d, (g.support.filter fun i => i % d = r).card ≤ l) :
    ¬ X ^ (d * p) - 1 ∣ f * g := by
  have hn : ∃ k : ℕ, d * p = p ^ k := by
    obtain ⟨k, rfl⟩ := hd
    exact ⟨k + 1, (pow_succ p k).symm⟩
  have hsum := Nat.add_lt_add
    (rootMultiplicity_lt_of_sparse hd hf hfdeg hfs)
    (rootMultiplicity_lt_of_sparse hd hg hgdeg hgs)
  rw [← prime_power_sub_one (K := K) hn, ← le_rootMultiplicity_iff (mul_ne_zero hf hg),
    rootMultiplicity_mul (mul_ne_zero hf hg), not_le]
  rw [← Nat.mul_add] at hsum
  exact hsum.trans_le (Nat.mul_le_mul_left d hml)

end A36.PrimePower
