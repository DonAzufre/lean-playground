module

public import LeanPlayground.A36.Cycle65.QRSign
public import LeanPlayground.A36.Cycle65.Interpolation
public import LeanPlayground.A36.ThreePrime.Collapse
import Mathlib.Tactic.Ring

/-! # Reducing the even part separately

Normalize the column sums before reduction. The multiplier relating them
to the even part of the narrow mode is integral. On nonzero columns it
reduces to a polynomial of degree six. Interpolation then forces the same
identity at zero, and the exceptional multiplier there forces a root.
-/

@[expose] public section

namespace A36.Cycle65

open Finset Polynomial FiveRows ThreePrime PrimePower IsLocalRing
open scoped Classical

variable {K : Type*} [Field K]

private theorem five_ne [CharP K 13] : (5 : K) ≠ 0 := by
  exact_mod_cast (mt (CharP.cast_eq_zero_iff K 13 5).mp (by decide : ¬13 ∣ 5))

private theorem gen_degree [CharP K 13] (v : K) (hv : v ^ 2 = 5)
    (p r : ZMod 13 → K) (hn : ∃ j, p j ≠ 0)
    (he : ∀ j, r j = (if j = 0 then 4 else -1 + v * (qrSign j : K)) * p j)
    (a c : ℕ) (ha : a ≤ 5) (hc : c ≤ 4) (hac : 2 ≤ a → c ≤ 3)
    (hp : width p ≤ a) (hr : width r ≤ 2 * c) : False := by
  have h5 : (5 : K) ≠ 0 := five_ne
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp [h5.symm] at hv
  have hn' : interpolant p ≠ 0 := by
    obtain ⟨j, hj⟩ := hn
    intro h
    exact hj (by rw [← eval_interpolant p j, h, eval_zero])
  rw [width_eq_degree p hn'] at hp
  let M := C v * X ^ 6 - 1
  have hm : M.natDegree = 6 := by
    have h : (C v * X ^ 6).natDegree = 6 := by rw [natDegree_C_mul hv0, natDegree_X_pow]
    rw [show M = C v * X ^ 6 - 1 by rfl, natDegree_sub_eq_left_of_natDegree_lt
      (by rw [h, natDegree_one]; decide), h]
  have hm0 : M ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at hm
    contradiction
  have hdeg : (M * interpolant p).natDegree = 6 + (interpolant p).natDegree := by
    rw [natDegree_mul hm0 hn', hm]
  have hdeg' := natDegree_lt r 8 (by decide) (by omega)
  have hpoly : M * interpolant p = interpolant r := by
    apply eq_of_degrees_lt_of_eval_index_eq (univ.erase (0 : ZMod 13))
      (ZMod.castHom_injective K).injOn
    · refine degree_le_natDegree.trans_lt ?_
      rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card, hdeg]
      exact_mod_cast (show 6 + (interpolant p).natDegree < 13 - 1 by omega)
    · refine degree_le_natDegree.trans_lt ?_
      rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
      exact_mod_cast (show (interpolant r).natDegree < 13 - 1 by omega)
    intro j hj
    have hs : (qrSign j : K) = (j.val : K) ^ 6 := by
      have h := congrArg (ZMod.castHom (dvd_refl 13) K)
        ((by decide +kernel : ∀ i : ZMod 13, (qrSign i : ZMod 13) = i ^ 6) j)
      rw [map_intCast, map_pow, ZMod.castHom_apply, ZMod.cast_eq_val] at h
      exact h
    simp only [ZMod.castHom_apply, ZMod.cast_eq_val, M, eval_mul, eval_sub, eval_C, eval_pow,
      eval_X, eval_one, eval_interpolant, he j, ite_eq_right (mem_erase.mp hj).1, hs]
    ring
  have h0 := congrArg (eval (0 : K)) hpoly
  simp [M] at h0
  have hP : p 0 = 0 := by
    have ep : eval 0 (interpolant p) = p 0 := by simpa using eval_interpolant p 0
    have er : eval 0 (interpolant r) = r 0 := by simpa using eval_interpolant r 0
    rw [ep, er, he, ite_eq_left rfl] at h0
    apply (mul_eq_zero.mp (show (5 : K) * p 0 = 0 from ?_)).resolve_left h5
    rw [show (5 : K) * p 0 = 4 * p 0 - -p 0 by ring, h0, sub_self]
  have hpos : (interpolant p).natDegree ≠ 0 := by
    intro heq
    have e := eval_interpolant p 0
    rw [eq_C_of_natDegree_eq_zero heq, eval_C, hP] at e
    exact hn' (by rw [eq_C_of_natDegree_eq_zero heq, e, C_0])
  have := natDegree_lt r 6 (by decide) (by have := hac (by omega); omega)
  rw [hpoly] at hdeg
  omega

private theorem scaled_width (V : ValuationSubring K) [CharP (ResidueField V) 13]
    (u : K) (hu : IsPrimitiveRoot u 13) (b : K)
    (p : ZMod 13 → K) (f : ZMod 13 → V) (hf : ∀ j, V.subtype (f j) = b * p j) :
    width (fun j => residue V (f j)) ≤
      weight (fun i : ZMod 13 => ∑ j : ZMod 13, p j * u ^ (i.val * j.val)) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hg (j) : V.valuation (V.subtype (f j)) ≤ 1 :=
    (V.valuation_le_one_iff _).mpr (f j).property
  have hh := (width_le_iff (fun j => residue V (f j)) _).mpr
    (collapse V u hu (fun j => V.subtype (f j)) hg)
  refine hh.trans (weight_le_of_support ?_)
  intro i hn
  simp_rw [hf, mul_assoc b, ← Finset.mul_sum] at hn
  exact right_ne_zero_of_mul hn

/-- Scale the column sums once. The even mode is an integral multiple
of these sums, so both width bounds hold in the same residue field. -/
theorem even_zero [CharZero K] (u : K) (hu : IsPrimitiveRoot u 13) (v : K) (hv : v ^ 2 = 5)
    (p r : ZMod 13 → K)
    (he : ∀ j, r j = (if j = 0 then 4 else -1 + v * (qrSign j : K)) * p j)
    (a c : ℕ) (ha : a ≤ 5) (hc : c ≤ 4) (hac : 2 ≤ a → c ≤ 3)
    (hp : weight (fun i : ZMod 13 => ∑ j : ZMod 13, p j * u ^ (i.val * j.val)) = a)
    (hr : weight (fun i : ZMod 13 => ∑ j : ZMod 13, r j * u ^ (i.val * j.val)) ≤ 2 * c) :
    ∀ j, p j = 0 := by
  by_contra! h
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨V, b, F, hchar, _, hF, ⟨s, k, hk⟩, _⟩ := rescale 13 (fun _ => p)
    ⟨0, h⟩
  have hint : v ∈ V := by
    apply V.mem_of_valuation_le_one
    by_contra! hlt
    have hpow := one_lt_pow₀ hlt (by decide : (2 : ℕ) ≠ 0)
    rw [← Valuation.map_pow, hv] at hpow
    exact hpow.not_ge (by simp)
  let W : V := ⟨v, hint⟩
  have heq : W ^ 2 = 5 := by
    apply V.subtype_injective
    rw [map_pow, map_ofNat]
    exact hv
  let g (j : ZMod 13) : V := (if j = 0 then 4 else -1 + W * (qrSign j : V)) * F s j
  have hg (j : ZMod 13) : V.subtype (g j) = b * r j := by
    simp only [he j, g, map_mul, apply_ite V.subtype, map_ofNat, map_add, map_neg, map_one,
      map_intCast, show V.subtype W = v from rfl, show V.subtype (F s j) = b * p j from hF s j]
    ring
  refine gen_degree (residue V W) (by rw [← map_pow, heq, map_ofNat])
    (fun j => residue V (F s j)) (fun j => residue V (g j)) ⟨k,hk⟩ ?_ a c ha hc hac
    ((scaled_width V u hu b p (F s) (hF s)).trans hp.le)
    ((scaled_width V u hu b r g hg).trans hr)
  intro j
  simp only [g, map_mul, apply_ite (residue V), map_ofNat, map_add, map_neg, map_one, map_intCast]

end A36.Cycle65
