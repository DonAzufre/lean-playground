module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper bound for the boxes of values in a finitely generated field

For a fixed denominator and a fixed family of field elements, only the polynomial
numerators need to be recorded. We encode each numerator by a bounded integer
coefficient for every possible exponent vector in a box.
-/

@[expose] public section

namespace A36.HalfRank

open MvPolynomial

private def encodeInt {q : ℕ} (a : ℤ) (h : a.natAbs ≤ 2^q) : Fin (2^(q+2)) :=
  ⟨(a + (↑(2^q : ℕ) : ℤ)).toNat, by
    rw [pow_add]
    have : 0 < (2 : ℕ)^q := by positivity
    omega⟩

private theorem encodeInt_injective {q : ℕ} {a b : ℤ}
    {ha : a.natAbs ≤ 2^q} {hb : b.natAbs ≤ 2^q}
    (h : encodeInt a ha = encodeInt b hb) : a = b := by
  have hv := congrArg Fin.val h
  dsimp only [encodeInt] at hv
  omega

private theorem outside_box {r q : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (h : P.totalDegree ≤ q) {m : Fin r →₀ ℕ} (hm : ¬ ∀ i, m i ≤ q) : P.coeff m = 0 := by
  by_contra hn
  apply hm
  intro i
  exact (le_degreeOf_of_mem_support i (mem_support_iff.mpr hn)).trans
    ((degreeOf_le_totalDegree P i).trans h)

private noncomputable def encodePoly {r q : ℕ} (P : MvPolynomial (Fin r) ℤ)
    (h : ∀ m, (P.coeff m).natAbs ≤ 2^q) :
    (Fin r → Fin (q+1)) → Fin (2^(q+2)) :=
  fun m => encodeInt _ (h (Finsupp.equivFunOnFinite.symm (fun i => (m i).val)))

private theorem encodePoly_injective {r q : ℕ} {P Q : MvPolynomial (Fin r) ℤ}
    (hP : P.totalDegree ≤ q) (hQ : Q.totalDegree ≤ q)
    {hp : ∀ m, (P.coeff m).natAbs ≤ 2^q} {hq : ∀ m, (Q.coeff m).natAbs ≤ 2^q}
    (h : encodePoly P hp = encodePoly Q hq) : P = Q := by
  apply MvPolynomial.ext
  intro m
  by_cases hm : ∀ i, m i ≤ q
  · let v : Fin r → Fin (q+1) := fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    have hv : Finsupp.equivFunOnFinite.symm (fun i => (v i).val) = m :=
      Finsupp.equivFunOnFinite.symm_apply_apply m
    have he := encodeInt_injective (congrFun h v)
    rwa [hv] at he
  · rw [outside_box hP hm, outside_box hQ hm]

private theorem exponent_bound (r s C i : ℕ) (hi : 1 ≤ i) :
    (C*i+2)*(C*i+1)^r*s ≤ ((C+2)*(C+1)^r*s)*i^(r+1) := by
  have h₁ : C*i+1 ≤ (C+1)*i := by rw [Nat.add_mul, one_mul]; omega
  have h₂ : C*i+2 ≤ (C+2)*i := by rw [Nat.add_mul]; omega
  calc
    _ ≤ (C+2)*i*((C+1)*i)^r*s :=
      Nat.mul_le_mul_right s (Nat.mul_le_mul h₂ (Nat.pow_le_pow_left h₁ _))
    _ = _ := by rw [mul_pow, pow_succ]; ring

/-- A common denominator at each scale and a bounded number of numerator
coordinates give the required cardinality bound. No independence is needed. -/
theorem counting {r : ℕ} (θ : Fin r → ℂ) (B : ℕ → Set ℂ)
    (C s : ℕ) (e : Fin s → ℂ) (D : MvPolynomial (Fin r) ℤ)
    (h : ∀ i, ∀ z ∈ B i, ∃ P : Fin s → MvPolynomial (Fin r) ℤ,
      z = (∑ k, e k * aeval θ (P k)) / aeval θ D ^ (2*i-1) ∧
      (∀ k, (P k).totalDegree ≤ C*i) ∧ ∀ k m, ((P k).coeff m).natAbs ≤ 2^(C*i)) :
    (∀ i, (B i).Finite) ∧ ∃ H : ℕ, ∀ i ≥ 1, (B i).ncard ≤ 2^(H * i^(r+1)) := by
  have hcount (i : ℕ) : (B i).Finite ∧
      (B i).ncard ≤ 2^((C*i+2)*(C*i+1)^r*s) := by
    choose P he hd hc using fun z : B i => h i z z.property
    let f := fun (z : B i) (k : Fin s) => encodePoly (P z k) (hc z k)
    have hinj : Function.Injective f := by
      intro x y hxy
      have hP : P x = P y := funext fun k =>
        encodePoly_injective (hd x k) (hd y k) (congrFun hxy k)
      apply Subtype.ext
      rw [he x, he y, hP]
    refine ⟨Set.finite_coe_iff.mp (Finite.of_injective f hinj), ?_⟩
    have hb := Nat.card_le_card_of_injective f hinj
    rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at hb
    simpa only [Fintype.card_fun, Fintype.card_fin, ← pow_mul] using hb
  exact ⟨fun i => (hcount i).1, (C+2)*(C+1)^r*s, fun i hi =>
    (hcount i).2.trans (Nat.pow_le_pow_right (by decide) (exponent_bound r s C i hi))⟩

end A36.HalfRank
