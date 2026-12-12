module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
# Making independent coordinates have independent values

Use the lexicographic degree of a rational function in an algebraically
independent tuple. Fractions of strictly negative degree form a proper
ideal in their multiplier ring. A valuation ring dominating this pair
orders all monomials strictly and still contains the rational constants.
-/

@[expose] public noncomputable section

namespace A36.Flags

open MvPolynomial MonomialOrder IsLocalRing Finset

variable {K : Type} [Field K] [CharZero K] {r : ℕ} {θ : Fin r → K}

private def Small (θ : Fin r → K) (z : K) : Prop :=
  z = 0 ∨ ∃ p q : MvPolynomial (Fin r) ℚ, q ≠ 0 ∧
    lex.degree p ≺[lex] lex.degree q ∧ z = aeval θ p / aeval θ q

private theorem eval_ne (h : AlgebraicIndependent ℚ θ) {p : MvPolynomial (Fin r) ℚ}
    (hp : p ≠ 0) : aeval θ p ≠ 0 :=
  fun hz => hp (h.eq_zero_of_aeval_eq_zero _ hz)

private theorem small_add (h : AlgebraicIndependent ℚ θ) {x y : K}
    (hx : Small θ x) (hy : Small θ y) : Small θ (x+y) := by
  rcases hx with rfl | ⟨p, q, hq, hpq, rfl⟩
  · simpa using hy
  rcases hy with rfl | ⟨u, v, hv, huv, rfl⟩
  · rw [add_zero]
    exact Or.inr ⟨p, q, hq, hpq, rfl⟩
  refine Or.inr ⟨p*v + q*u, q*v, mul_ne_zero hq hv, ?_, ?_⟩
  · refine degree_add_le.trans_lt (max_lt (degree_mul_le.trans_lt ?_)
      (degree_mul_le.trans_lt ?_))
    · rw [degree_mul hq hv, map_add, map_add]
      exact add_lt_add_left hpq _
    · rw [degree_mul hq hv, map_add, map_add]
      exact add_lt_add_right huv _
  · rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ (eval_ne h hq) (eval_ne h hv)]

private theorem small_mul {x y : K} (hx : Small θ x) (hy : Small θ y) : Small θ (x*y) := by
  rcases hx with rfl | ⟨p, q, hq, hpq, rfl⟩
  · exact Or.inl (zero_mul _)
  rcases hy with rfl | ⟨u, v, hv, huv, rfl⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨p*u, q*v, mul_ne_zero hq hv, degree_mul_le.trans_lt ?_, ?_⟩
  · rw [degree_mul hq hv, map_add, map_add]
    exact add_lt_add hpq huv
  · rw [map_mul, map_mul, div_mul_div_comm]

private theorem small_rat (c : ℚ) {x : K} (hx : Small θ x) :
    Small θ (algebraMap ℚ K c * x) := by
  rcases hx with rfl | ⟨p, q, hq, hpq, rfl⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨C c * p, q, hq, degree_mul_le.trans_lt ?_, ?_⟩
  · rwa [degree_C, zero_add]
  · rw [map_mul, aeval_C, mul_div_assoc]

private def multipliers (h : AlgebraicIndependent ℚ θ) : Subring K where
  carrier := {x | ∀ y, Small θ y → Small θ (x*y)}
  zero_mem' := fun _ _ => Or.inl (zero_mul _)
  one_mem' := fun y hy => by simpa using hy
  add_mem' {x y} hx hy z hz := by rw [add_mul]; exact small_add h (hx z hz) (hy z hz)
  mul_mem' {x y} hx hy z hz := by rw [mul_assoc]; exact hx _ (hy z hz)
  neg_mem' {x} hx z hz := by
    simpa only [map_neg, map_one, neg_mul, one_mul] using small_rat (-1) (hx z hz)

private def infinitesimals (h : AlgebraicIndependent ℚ θ) : Ideal (multipliers h) where
  carrier := {x | Small θ x.val}
  zero_mem' := Or.inl rfl
  add_mem' := small_add h
  smul_mem' x y hy := x.property y hy

private theorem infinitesimals_proper (h : AlgebraicIndependent ℚ θ) :
    infinitesimals h ≠ ⊤ := by
  apply (Ideal.ne_top_iff_one _).mpr
  intro he
  change Small θ 1 at he
  rcases he with he | ⟨p, q, hq, hpq, he⟩
  · exact one_ne_zero he
  · have he' : p = q := h ((div_eq_one_iff_eq (eval_ne h hq)).mp he.symm)
    exact (lt_irrefl _) (he' ▸ hpq)

private theorem monomial_value (V : ValuationSubring K) (θ : Fin r → K) (d : Fin r →₀ ℕ) :
    V.valuation (aeval θ (monomial d (1 : ℚ))) = ∏ j, V.valuation (θ j) ^ d j := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), map_prod]
  simp only [map_pow]

/-- Distinct ordinary monomials in an algebraically independent tuple can
be separated simultaneously by a valuation of residue characteristic zero. -/
theorem independent_nat_values (h : AlgebraicIndependent ℚ θ) :
    ∃ V : ValuationSubring K, CharZero (ResidueField V) ∧
      ∀ a b : Fin r → ℕ, (∏ j, V.valuation (θ j) ^ a j) =
        (∏ j, V.valuation (θ j) ^ b j) → a = b := by
  obtain ⟨V, hle, hV⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := multipliers h) (infinitesimals h) (infinitesimals_proper h)
  refine ⟨V, ?_, ?_⟩
  · let ι : ℚ →+* ResidueField V := (residue V).comp
      ((algebraMap ℚ K).codRestrict V.toSubring fun c => hle (fun _ hz => small_rat c hz))
    refine ⟨fun m n he => Nat.cast_injective (R := ℚ) (ι.injective ?_)⟩
    rwa [map_natCast, map_natCast]
  have strict (a b : Fin r →₀ ℕ) (hab : a ≺[lex] b) :
      (∏ j, V.valuation (θ j) ^ a j) < (∏ j, V.valuation (θ j) ^ b j) := by
    let p := monomial a (1 : ℚ)
    let q := monomial b (1 : ℚ)
    have hq : q ≠ 0 := mt monomial_eq_zero.mp one_ne_zero
    have hs : Small θ (aeval θ p / aeval θ q) := by
      refine Or.inr ⟨p, q, hq, ?_, rfl⟩
      simpa [p, q, degree_monomial] using hab
    have hx : aeval θ p / aeval θ q ∈ multipliers h := fun _ hy => small_mul hs hy
    have hv : V.valuation (aeval θ p / aeval θ q) < 1 :=
      V.mem_nonunits_iff.mp (hV ⟨⟨_, hx⟩, hs, rfl⟩)
    rw [Valuation.map_div, div_lt_one₀ (V.valuation.pos_iff.mpr (eval_ne h hq))] at hv
    rwa [← monomial_value V θ a, ← monomial_value V θ b]
  intro a b hab
  let A := Finsupp.equivFunOnFinite.symm a
  let B := Finsupp.equivFunOnFinite.symm b
  have he : (∏ j, V.valuation (θ j) ^ A j) = (∏ j, V.valuation (θ j) ^ B j) := by
    have ha (j : Fin r) : A j = a j := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply a) j
    have hb (j : Fin r) : B j = b j := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply b) j
    simpa only [ha, hb] using hab
  rcases lt_trichotomy (lex.toSyn A) (lex.toSyn B) with hlt | heq | hgt
  · exact ((strict A B hlt).ne he).elim
  · exact Finsupp.equivFunOnFinite.symm.injective (lex.toSyn.injective heq)
  · exact ((strict B A hgt).ne he.symm).elim

/-- A valuation of residue characteristic zero whose values on a given
algebraically independent tuple have no nontrivial integral relation. -/
theorem independent_values (h : AlgebraicIndependent ℚ θ) :
    ∃ V : ValuationSubring K, CharZero (ResidueField V) ∧
      ∀ a : Fin r → ℤ, (∏ j, V.valuation (θ j) ^ a j) = 1 → a = 0 := by
  obtain ⟨V, hV, hsep⟩ := independent_nat_values h
  have hn (j : Fin r) : V.valuation (θ j) ≠ 0 := by
    apply V.valuation.ne_zero_iff.mpr
    simpa using eval_ne h (X_ne_zero j)
  refine ⟨V, hV, fun a ha => ?_⟩
  have he (j : Fin r) : V.valuation (θ j) ^ a j =
      V.valuation (θ j) ^ (a j).toNat / V.valuation (θ j) ^ (-a j).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hn j), Int.toNat_sub_toNat_neg]
  simp only [he, prod_div_distrib] at ha
  have hab := hsep (fun j => (a j).toNat) (fun j => (-a j).toNat)
    ((div_eq_one_iff_eq (prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hn j))).mp ha)
  funext j
  have hj : (a j).toNat = (-a j).toNat := congrFun hab j
  change a j = 0
  omega

end A36.Flags
