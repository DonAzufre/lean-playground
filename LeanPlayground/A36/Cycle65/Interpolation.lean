module

public import LeanPlayground.A36.FiveRows.Width
public import LeanPlayground.A36.FiveThree.Single
public import LeanPlayground.A36.Weight
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Group.ForwardDiff

/-!
# Interpolation on the thirteen columns

A row is represented by its Lagrange interpolant on the prime field.
Its cyclic differences are forward differences evaluated at reflected
nodes. Since factorials up to twelve are nonzero, the width of a nonzero
row is exactly one more than the degree. Rows attaining the support
bound are scalar multiples of monic polynomials over the prime field.
-/

@[expose] public section

namespace A36.Cycle65

open Finset Polynomial FiveRows
open scoped Classical

variable {K : Type*} [Field K] [CharP K 13]

/-- The unique polynomial of degree below thirteen with prescribed values. -/
noncomputable def interpolant (v : ZMod 13 → K) : K[X] :=
  Lagrange.interpolate univ (ZMod.castHom (dvd_refl 13) K) v

private theorem eval_node (v : ZMod 13 → K) (j : ZMod 13) :
    (interpolant v).eval (ZMod.castHom (dvd_refl 13) K j) = v j :=
  Lagrange.eval_interpolate_at_node v (ZMod.castHom_injective K).injOn (mem_univ j)

theorem eval_interpolant (v : ZMod 13 → K) (j : ZMod 13) :
    (interpolant v).eval (j.val : K) = v j := by
  simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using eval_node v j

private theorem small (v : ZMod 13 → K) : (interpolant v).natDegree < 13 := by
  by_cases h : interpolant v = 0
  · simp [h]
  rw [natDegree_lt_iff_degree_lt h]
  have hd := Lagrange.degree_interpolate_lt v
    (s := univ) (v := ZMod.castHom (dvd_refl 13) K) (ZMod.castHom_injective K).injOn
  rw [card_univ, ZMod.card] at hd
  exact hd

theorem interpolant_neg (v : ZMod 13 → K) :
    interpolant (fun j => v (-j)) = (interpolant v).comp (-X) := by
  symm
  apply Lagrange.eq_interpolate_of_eval_eq _ (ZMod.castHom_injective K).injOn
  · refine degree_le_natDegree.trans_lt ?_
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one, card_univ, ZMod.card]
    exact_mod_cast small v
  · intro i _
    rw [eval_comp, eval_neg, eval_X, ← map_neg, eval_node]

private theorem iter_eval (v : ZMod 13 → K) (k : ℕ) (j : ZMod 13) :
    (FiveRows.diff^[k] (fun i => v (-i))) j =
      (fwdDiff (1 : K))^[k] (interpolant v).eval (ZMod.castHom (dvd_refl 13) K (-j)) := by
  induction k generalizing j with
  | zero => exact (eval_node v (-j)).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', FiveRows.diff,
      ih, ih, fwdDiff, neg_sub, sub_eq_neg_add (1 : ZMod 13) j, map_add, map_one]

private theorem iter_width (v : ZMod 13 → K) (k : ℕ) :
    width (FiveRows.diff^[k] (fun i => v (-i))) = width v - k := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  induction k with
  | zero => exact width_neg v
  | succ k ih =>
    rw [Function.iterate_succ_apply', width_diff, ih, Nat.sub_sub]

theorem width_eq_degree (v : ZMod 13 → K) (h : interpolant v ≠ 0) :
    width v = (interpolant v).natDegree + 1 := by
  let P := interpolant v
  have hzero : width (FiveRows.diff^[P.natDegree + 1] (fun i => v (-i))) = 0 := by
    apply (width_zero_iff _).mpr
    intro j
    rw [iter_eval, show interpolant v = P from rfl, P.fwdDiff_iter_degree_add_one_eq_zero]
    rfl
  have hn : width (FiveRows.diff^[P.natDegree] (fun i => v (-i))) ≠ 0 := by
    intro he
    have e := (width_zero_iff _).mp he 0
    rw [iter_eval, show interpolant v = P from rfl, P.fwdDiff_iter_degree_eq_factorial,
      Pi.smul_apply, Pi.natCast_apply, smul_eq_mul] at e
    have hf : (P.natDegree.factorial : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K 13]
      exact (by decide +kernel : ∀ n : Fin 13, ¬13 ∣ n.val.factorial) ⟨_, small v⟩
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr h) hf e
  rw [iter_width] at hzero hn
  change width v = P.natDegree + 1
  omega

theorem coeff_lt_width (v : ZMod 13 → K) (k : ℕ) (h : (interpolant v).coeff k ≠ 0) :
    k < width v := by
  have hn : interpolant v ≠ 0 := by intro he; simp [he] at h
  rw [width_eq_degree v hn]
  exact Nat.lt_succ_of_le (le_natDegree_of_ne_zero h)

theorem coeff_top (v : ZMod 13 → K) (h : width v ≠ 0) :
    (interpolant v).coeff (width v - 1) ≠ 0 := by
  have hn : interpolant v ≠ 0 := by
    intro he
    apply h
    exact (width_zero_iff v).mpr fun j => by rw [← eval_interpolant v j, he, eval_zero]
  rw [width_eq_degree v hn, Nat.add_sub_cancel, coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr hn

theorem natDegree_lt (v : ZMod 13 → K) (m : ℕ) (hm : 1 ≤ m) (h : width v ≤ m) :
    (interpolant v).natDegree < m := by
  by_cases hn : interpolant v = 0
  · rw [hn, natDegree_zero]
    exact hm
  rw [width_eq_degree v hn] at h
  exact h

theorem width_lt_of_coeffs (v : ZMod 13 → K) (m : ℕ)
    (h : ∀ k, m ≤ k → (interpolant v).coeff k = 0) : width v ≤ m := by
  by_contra! he
  exact coeff_top v (by omega) (h _ (by omega))

theorem interpolant_sum (c : ZMod 5 → K) (B : ZMod 5 → ZMod 13 → K) :
    interpolant (fun j => ∑ r, B r j * c r) = ∑ r, C (c r) * interpolant (B r) := by
  have he : (fun j => ∑ r, B r j * c r) = ∑ r, c r • B r := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (c _)]
  simp only [he, interpolant, map_sum, map_smul, C_mul']

/-- Inversion in the row variable commutes with interpolation in the column variable. -/
theorem invert {w : K} (hw : IsPrimitiveRoot w 5) (B : ZMod 5 → ZMod 13 → K) (r : ZMod 5) :
    ∑ l : ZMod 5, C (w ^ (l.val * (-r).val)) *
      interpolant (fun j => ∑ s : ZMod 5, B s j * w ^ (l.val * s.val)) =
      C (5 : K) * interpolant (B r) := by
  rw [← interpolant_sum (fun l : ZMod 5 => w ^ (l.val * (-r).val))
    (fun l j => ∑ s : ZMod 5, B s j * w ^ (l.val * s.val))]
  simp_rw [fun j => FiveThree.inv5 hw (fun s => B s j) r]
  have he : (fun j => B r j * 5) = (5 : K) • B r := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [he, interpolant, map_smul, C_mul']
  rfl

private theorem scaled_nodal (v : ZMod 13 → K) (S : Finset (ZMod 13))
    (hz : ∀ j ∈ S, v j = 0) (hdeg : (interpolant v).natDegree ≤ #S) :
    interpolant v = C ((interpolant v).coeff #S) *
      Lagrange.nodal S (ZMod.castHom (dvd_refl 13) K) := by
  let e := ZMod.castHom (dvd_refl 13) K
  let Q := Lagrange.nodal S e
  have hQ : Q.natDegree = #S := Lagrange.natDegree_nodal
  have hc : Q.coeff #S = 1 := by
    rw [← hQ]
    exact Lagrange.nodal_monic.coeff_natDegree
  let P := interpolant v - C ((interpolant v).coeff #S) * Q
  have hP : P.degree < ↑(#S) := by
    rw [degree_lt_iff_coeff_zero]
    intro k hk
    rw [show P = interpolant v - C ((interpolant v).coeff #S) * Q from rfl,
      coeff_sub, coeff_C_mul]
    rcases hk.eq_or_lt with rfl|hl
    · rw [hc, mul_one, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hl),
        coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hl), mul_zero, sub_zero]
  have he (j) (hj : j ∈ S) : P.eval (e j) = 0 := by
    dsimp only [P, Q]
    rw [eval_sub, eval_mul, Lagrange.eval_nodal_at_node hj, mul_zero, sub_zero]
    exact (eval_node v j).trans (hz j hj)
  have hzero : P = 0 := (Lagrange.eq_interpolate_of_eval_eq (0 : ZMod 13 → K)
    (v := e) (ZMod.castHom_injective K).injOn hP he).trans (map_zero _)
  exact sub_eq_zero.mp hzero

/-- A row with at most `14 - m` entries and width at most `m` is a
multiple of a monic polynomial over the prime field. -/
theorem coeff_ratio (v : ZMod 13 → K) (m : ℕ) (hm : 1 ≤ m) (h : width v ≤ m)
    (hwt : weight v ≤ 14 - m) (k : ℕ) :
    ∃ d : ZMod 13, (interpolant v).coeff k = (interpolant v).coeff (m-1) * (d.val : K) := by
  by_cases hv : ∃ j, v j ≠ 0
  · have hw : 0 < weight v := by
      obtain ⟨j, hj⟩ := hv
      exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    have hc := card_filter_add_card_filter_not (s := univ) (fun j => v j = 0)
    rw [card_univ, ZMod.card] at hc
    change #{j | v j = 0} + weight v = 13 at hc
    obtain ⟨S, hs, hs'⟩ := exists_subset_card_eq (show m - 1 ≤ #{j | v j = 0} by omega)
    have he := scaled_nodal v S (fun _ hj => (mem_filter.mp (hs hj)).2)
      (by have := natDegree_lt v m hm h; omega)
    let Q := Lagrange.nodal S (id : ZMod 13 → ZMod 13)
    let e := ZMod.castHom (dvd_refl 13) K
    have hQ : Q.map e = Lagrange.nodal S e := by
      simp only [Q, Lagrange.nodal, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, id_eq]
    refine ⟨Q.coeff k, ?_⟩
    have hcoeff := congrArg (fun p : K[X] => p.coeff k) he
    change (interpolant v).coeff k = (C ((interpolant v).coeff #S) * Lagrange.nodal S e).coeff k
      at hcoeff
    rw [← hQ, coeff_C_mul, coeff_map, hs'] at hcoeff
    simpa only [e, ZMod.castHom_apply, ZMod.cast_eq_val] using hcoeff
  · have he : v = 0 := funext fun j => not_ne_iff.mp (fun hj => hv ⟨j, hj⟩)
    exact ⟨0, by simp [he, interpolant]⟩

end A36.Cycle65
