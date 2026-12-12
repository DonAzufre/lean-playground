module

public import LeanPlayground.A36.PrimePower.Convolution
public import LeanPlayground.A36.PrimePower.Reduction
public import LeanPlayground.A36.Weight
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Reduction of Fourier zeros in prime-power order

Each zero Fourier coefficient gives a distinct linear factor over the
original field. Their product is monic, so divisibility descends to the
valuation ring, before all these roots become one in the residue field.
Roots of order prime to the residue characteristic retain their order.
-/

@[expose] public section

namespace A36.ThreePrime

open Polynomial Finset IsLocalRing PrimePower

variable {K : Type*} [Field K] {p : ℕ}
  (V : ValuationSubring K) [CharP (ResidueField V) p]

/-- No nontrivial root of unity of order prime to `p` can reduce to one.
Otherwise the zero geometric sum would reduce to its nonzero length. -/
theorem primitive_reduce {n : ℕ} (hn : ¬ p ∣ n)
    (ζ : V) (hζ : IsPrimitiveRoot (ζ : K) n) : IsPrimitiveRoot (residue V ζ) n := by
  have h : IsPrimitiveRoot ζ n :=
    IsPrimitiveRoot.of_map_of_injective (f := V.subtype) hζ V.subtype_injective
  refine ⟨by rw [← map_pow, h.pow_eq_one, map_one], ?_⟩
  intro i hi
  by_contra hd
  have hne : ζ ^ i ≠ 1 := mt (h.dvd_of_pow_eq_one i) hd
  have hz : ∑ j ∈ range n, (ζ ^ i) ^ j = 0 := by
    have hmul := geom_sum_mul (ζ ^ i) n
    rw [← pow_mul, Nat.mul_comm, pow_mul, h.pow_eq_one, one_pow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)
  apply hn
  rw [← CharP.cast_eq_zero_iff (ResidueField V) p n]
  simpa [map_sum, map_pow, hi] using congrArg (residue V) hz

private theorem map_poly [NeZero p] {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (g : ZMod p → R) :
    (poly g).map φ = poly (fun j => φ (g j)) := by
  simp only [poly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X]

/-- Fourier support over the original field bounds the order of vanishing
of the reduced coefficient polynomial at one. -/
theorem collapse_of_power [Fact p.Prime] {q : ℕ} [NeZero q] (hq : ∃ k : ℕ, q = p ^ k)
    (ζ : K) (hζ : IsPrimitiveRoot ζ q)
    (g : ZMod q → K) (hg : ∀ j, V.valuation (g j) ≤ 1) :
    (X - 1) ^ (q - weight (fun i : ZMod q => ∑ j, g j * ζ ^ (i.val * j.val))) ∣
      poly (fun j => reduce V (g j) (hg j)) := by
  classical
  let F (i : ZMod q) := ∑ j, g j * ζ ^ (i.val * j.val)
  let zeros := ({i : ZMod q | F i ≠ 0} : Finset (ZMod q))ᶜ
  have hcard : zeros.card = q - weight F := by
    unfold zeros
    rw [card_compl, ZMod.card]
    rfl
  have hmem : ζ ∈ V := by
    rw [← V.valuation_le_one_iff, ← pow_le_one_iff_of_nonneg zero_le (NeZero.ne q),
      ← Valuation.map_pow, hζ.pow_eq_one, map_one]
  let z : V := ⟨ζ, hmem⟩
  let a (j : ZMod q) : V := ⟨g j, (V.valuation_le_one_iff _).mp (hg j)⟩
  have hpow : z ^ q = 1 := by
    apply V.subtype_injective
    rw [map_pow, map_one]
    exact hζ.pow_eq_one
  have hz : residue V z = 1 := by
    apply sub_eq_zero.mp
    apply eq_zero_of_pow_eq_zero (n := q)
    have hsub : (residue V z - 1) ^ q = residue V z ^ q - 1 := by
      obtain ⟨k, hq⟩ := hq
      rw [hq, sub_pow_char_pow, one_pow]
    rw [hsub, ← map_pow, hpow, map_one, sub_self]
  have hinj : Function.Injective (fun i : ZMod q => ζ ^ i.val) := by
    intro i j h
    exact ZMod.val_injective _ (hζ.pow_inj i.val_lt j.val_lt h)
  have hdiv : (∏ i ∈ zeros, (X - C (z ^ i.val))) ∣ poly a := by
    apply (map_dvd_map V.subtype V.subtype_injective
      (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)).mp
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, map_pow V.subtype, map_poly]
    change (∏ i ∈ zeros, (X - C (ζ ^ i.val))) ∣ poly g
    apply prod_dvd_of_coprime ((pairwise_coprime_X_sub_C hinj).set_pairwise _)
    intro i hi
    have hzero : F i = 0 := by simpa [zeros] using hi
    rw [dvd_iff_isRoot, IsRoot.def]
    simpa only [poly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
      ← pow_mul, F] using hzero
  have h := Polynomial.map_dvd (residue V) hdiv
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    map_pow (residue V), hz, one_pow, C_1, prod_const, map_poly, hcard] at h
  exact h

/-- The prime-order case. -/
theorem collapse [Fact p.Prime] (ζ : K) (hζ : IsPrimitiveRoot ζ p)
    (g : ZMod p → K) (hg : ∀ j, V.valuation (g j) ≤ 1) :
    (X - 1) ^ (p - weight (fun i : ZMod p => ∑ j, g j * ζ ^ (i.val * j.val))) ∣
      poly (fun j => reduce V (g j) (hg j)) :=
  collapse_of_power V ⟨1, (pow_one p).symm⟩ ζ hζ g hg

end A36.ThreePrime
