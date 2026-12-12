module
public import LeanPlayground.A36.FiveRows.Width
public import LeanPlayground.A36.Cycle65.Interpolation
public import LeanPlayground.A36.ThreePrime.Rows
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod

/-!
# Quadratic classes from odd rows in characteristic thirteen

On the support of row one the second mode is a fixed multiple of that
row. The mode is odd and has degree at most four, so only its linear
and cubic terms can be present. Multiplicity at one forces the first
moment on that support to vanish, and the third as well when the
cubic term occurs. The resulting determinant singles out the two
quadratic classes among the symmetric six-element subsets.
-/

@[expose] public section

namespace A36.Cycle65

open Finset FiveRows Polynomial PrimePower

private def mask (a b c d e f : Bool) : Finset (ZMod 13) :=
  {j | if j = 0 then False else if j = 1 ∨ j = -1 then a else
    if j = 2 ∨ j = -2 then b else if j = 3 ∨ j = -3 then c else
    if j = 4 ∨ j = -4 then d else if j = 5 ∨ j = -5 then e else f}

private def μ (S : Finset (ZMod 13)) (k : ℕ) : ZMod 13 := ∑ j ∈ S, j ^ k

private def shape (S : Finset (ZMod 13)) : Prop :=
  S = univ.filter (fun j => j ^ 6 = 1) ∨ S = univ.filter (fun j => j ^ 6 = -1)

/-- Inspect one Boolean flag per pair of opposite nonzero residues. -/
private theorem check : ∀ a b c d e f : Bool,
    let S := mask a b c d e f
    S.card = 6 → μ S 2 = 0 ∨ μ S 2 * μ S 6 = μ S 4 ^ 2 → shape S := by
  unfold shape
  decide +kernel

private theorem shape_of_moments (S : Finset (ZMod 13)) (hs : S.card = 6) (hz : 0 ∉ S)
    (he : ∀ j, -j ∈ S ↔ j ∈ S)
    (hm : μ S 2 = 0 ∨ μ S 2 * μ S 6 = μ S 4 ^ 2) : shape S := by
  let b (j : ZMod 13) := decide (j ∈ S)
  have h : S = mask (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) := by
    ext j
    simp only [mask, mem_filter, mem_univ, true_and, b]
    split_ifs with h0 h1 h2 h3 h4 h5
    · simpa [h0] using hz
    · rcases h1 with rfl|rfl <;> simp [he]
    · rcases h2 with rfl|rfl <;> simp [he]
    · rcases h3 with rfl|rfl <;> simp [he]
    · rcases h4 with rfl|rfl <;> simp [he]
    · rcases h5 with rfl|rfl <;> simp [he]
    · have hall := (by decide +kernel : ∀ j : ZMod 13, j = 0 ∨
        (j = 1 ∨ j = -1) ∨ (j = 2 ∨ j = -2) ∨ (j = 3 ∨ j = -3) ∨
        (j = 4 ∨ j = -4) ∨ (j = 5 ∨ j = -5) ∨ j = 6 ∨ j = -6) j
      have h6 := (((((hall.resolve_left h0).resolve_left h1).resolve_left h2).resolve_left
        h3).resolve_left h4).resolve_left h5
      rcases h6 with rfl|rfl <;> simp [he]
  rw [h] at hs hm ⊢
  exact check _ _ _ _ _ _ hs hm

variable {K : Type*} [Field K]

/-- Multiplication of each coefficient by its index costs one order
of vanishing at one. -/
private theorem moment (v : ZMod 13 → K) (k : ℕ)
    (h : (X - 1) ^ (k + 1) ∣ poly v) : ∑ j, (j.val : K) ^ k * v j = 0 := by
  induction k generalizing v with
  | zero =>
    rw [pow_one, ← C_1, dvd_iff_isRoot] at h
    simpa [poly, eval_finsetSum] using (show (poly v).eval 1 = 0 from h)
  | succ k ih =>
    have hd := pow_sub_one_dvd_derivative_of_pow_dvd h
    have he : poly (fun j => (j.val : K) * v j) = X * derivative (poly v) := by
      simp only [poly, derivative_sum, derivative_C_mul_X_pow, Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases hz : j.val = 0
      · simp [hz]
      rw [mul_left_comm X, ← pow_succ', Nat.sub_add_cancel (by omega), mul_comm _ (v j)]
    have h' := ih (fun j => (j.val : K) * v j) (by rw [he]; exact dvd_mul_of_dvd_right hd _)
    simpa only [pow_succ, mul_assoc] using h'

variable [CharP K 13]

private theorem two_ne : (2 : K) ≠ 0 := by
  exact_mod_cast (mt (CharP.cast_eq_zero_iff K 13 2).mp (by decide : ¬ 13 ∣ 2))

private theorem odd_zero (v : ZMod 13 → K) (h : ∀ j, v (-j) = -v j) : v 0 = 0 := by
  apply (mul_eq_zero.mp (show 2 * v 0 = 0 from ?_)).resolve_left two_ne
  rw [two_mul]
  have he := h 0
  rw [neg_zero] at he
  exact add_eq_zero_iff_eq_neg.mpr he

private theorem odd_cubic (v : ZMod 13 → K) (ho : ∀ j, v (-j) = -v j)
    (hpos : 0 < width v) (hs : width v ≤ 5) :
    ∃ a b : K, (b = 0 → a ≠ 0) ∧ (width v ≤ 3 → b = 0) ∧
      ∀ j, v j = a * (j.val : K) + b * (j.val : K) ^ 3 := by
  let P := interpolant v
  have hd : P.natDegree < 5 := natDegree_lt v 5 (by decide) hs
  have hp (j) : v j = P.coeff 1 * (j.val : K) + P.coeff 3 * (j.val : K) ^ 3 := by
    have he := eval_interpolant v j
    have hn := eval_interpolant v (-j)
    have hj : ((-j).val : K) = -(j.val : K) := by
      rw [← ZMod.cast_eq_val, ZMod.cast_neg (dvd_refl 13), ZMod.cast_eq_val]
    rw [hj, ho] at hn
    apply mul_left_cancel₀ (two_ne (K := K))
    calc
      _ = P.eval (j.val : K) - P.eval (-(j.val : K)) := by rw [he, hn]; ring
      _ = _ := by simp only [eval_eq_sum_range' hd, sum_range_succ, sum_range_zero]; ring
  refine ⟨P.coeff 1, P.coeff 3, ?_, ?_, hp⟩
  · intro h h'
    apply hpos.ne'
    exact (width_zero_iff _).mpr fun j => by rw [hp, h, h', zero_mul, zero_mul, add_zero]
  intro h
  exact by_contra fun hn => (coeff_lt_width v 3 hn).not_ge h

private theorem smaller (v : ZMod 13 → K) (ho : ∀ j, v (-j) = -v j)
    (hp : 0 < width v) : 2 ≤ width v := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  by_contra! h
  obtain ⟨x, hx, he⟩ := (width_one_iff v).mp (by omega)
  exact hx ((he 0).symm.trans (odd_zero v ho))

/-- Eliminate the two coefficients of the odd cubic using the moments. -/
private theorem determinant (v : ZMod 13 → K) (ho : ∀ j, v (-j) = -v j)
    (hpos : 0 < width v) (hs : width v ≤ 5) (S : Finset (ZMod 13))
    (hm : ∀ k : ℕ, k < width v → ∑ j ∈ S, (j.val : K) ^ k * v j = 0) :
    μ S 2 = 0 ∨ μ S 2 * μ S 6 = μ S 4 ^ 2 := by
  obtain ⟨a, b, hne, hlow, he⟩ := odd_cubic v ho hpos hs
  let ι := ZMod.castHom (dvd_refl 13) K
  have h (k : ℕ) (hk : k < width v) :
      a * ι (μ S (k + 1)) + b * ι (μ S (k + 3)) = 0 := by
    rw [← hm k hk]
    simp only [μ, ι, map_sum, map_pow, ZMod.castHom_apply, ZMod.cast_eq_val,
      Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [he, pow_add, pow_add]
    ring
  have h1 := h 1 (smaller v ho hpos)
  by_cases hb : b = 0
  · left
    rw [hb, zero_mul, add_zero] at h1
    exact (map_eq_zero_iff ι (ZMod.castHom_injective K)).mp
      ((mul_eq_zero.mp h1).resolve_left (hne hb))
  right
  have h3 := h 3 (lt_of_not_ge fun hle => hb (hlow hle))
  apply ZMod.castHom_injective K
  rw [map_mul, map_pow]
  apply mul_left_cancel₀ hb
  change b * (ι (μ S 2) * ι (μ S 6)) = b * ι (μ S 4) ^ 2
  rw [mul_left_comm, show b * ι (μ S 6) = -(a * ι (μ S 4)) from
    eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h3), sq, ← mul_assoc,
    show b * ι (μ S 4) = -(a * ι (μ S 2)) from
    eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h1)]
  ring

private theorem first_width (w : K) (hw : IsPrimitiveRoot w 5)
    (B : ZMod 5 → ZMod 13 → K) (hsym : ∀ r j, B (-r) (-j) = B r j)
    (hzero : ∀ j, ∑ r : ZMod 5, B r j * w ^ (0 * r.val) = 0)
    (b c : ℕ)
    (h1 : width (fun j => ∑ r : ZMod 5, B r j * w ^ (1 * r.val)) = b)
    (h2 : width (fun j => ∑ r : ZMod 5, B r j * w ^ (2 * r.val)) = c)
    (hbc : c ≤ b) : width (B 1) ≤ b := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let Y (l : ZMod 5) (j : ZMod 13) := ∑ r : ZMod 5, B r j * w ^ (l.val * r.val)
  have hp (i : ℕ) : w ^ (i % 5) = w ^ i := by rw [hw.eq_orderOf, pow_mod_orderOf]
  have hn (l : ZMod 5) : width (Y (-l)) = width (Y l) := by
    rw [← width_neg (Y l)]
    apply congrArg width
    funext j
    unfold Y
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun r => ?_
    rw [Equiv.neg_apply, hsym, ← hp, ← ZMod.val_mul,
      ← hp (l.val * (-r).val), ← ZMod.val_mul, neg_mul, mul_neg]
  have hm (l : ZMod 5) : width (Y l) ≤ b := by
    have hb : width (Y 1) = b := h1
    have hc : width (Y 2) = c := h2
    rcases (by decide : ∀ r : ZMod 5, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = -1 ∨ r = -2) l
      with rfl|rfl|rfl|rfl|rfl
    · exact ((width_zero_iff _).mpr hzero).le.trans b.zero_le
    · exact hb.le
    · exact hc.le.trans hbc
    · rw [hn, hb]
    · rwa [hn, hc]
  have h5 : ((5 : ℕ) : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K 13 5).mp (by decide)
  have H := ThreePrime.combination hw h5 B (fun _ => b)
    (fun l => (width_le_iff _ _).mp (hm l))
    (fun r => if r = 1 then 1 else 0) b (fun _ h => (lt_irrefl _ h).elim)
  apply (width_le_iff _ _).mpr
  simpa [ite_mul] using H

open scoped Classical

/-- The two nonzero row pairs occupy complementary quadratic classes. -/
theorem quadratic (w : K) (hw : IsPrimitiveRoot w 5) (B : ZMod 5 → ZMod 13 → K)
    (hsym : ∀ r j, B (-r) (-j) = B r j) (b c : ℕ)
    (h1 : width (fun j => ∑ r : ZMod 5, B r j * w ^ (1 * r.val)) = b)
    (h2 : width (fun j => ∑ r : ZMod 5, B r j * w ^ (2 * r.val)) = c)
    (hbc : c ≤ b) (ht : b + c ≤ 13) (hp : 0 < c)
    (hodd : (∀ j, B 0 j = 0) ∧ (∀ j, B 1 (-j) = -B 1 j) ∧
      (∀ j, B 2 (-j) = -B 2 j) ∧ weight (B 1) = 6 ∧ weight (B 2) = 6 ∧
      (∀ j, B 1 j = 0 ∨ B 2 j = 0)) :
    ∃ ε : ZMod 13, (ε = 1 ∨ ε = -1) ∧ (∀ j : ZMod 13, B 1 j ≠ 0 ↔ j ^ 6 = ε) ∧
      (∀ j : ZMod 13, B 2 j ≠ 0 ↔ j ^ 6 = -ε) := by
  obtain ⟨hZ, ho₁, ho₂, hs₁, hs₂, hd⟩ := hodd
  let Y (j : ZMod 13) := ∑ r : ZMod 5, B r j * w ^ (2 * r.val)
  have hf (n : ℕ) (j : ZMod 13) : (∑ r : ZMod 5, B r j * w ^ (n * r.val)) =
      B 1 j * (w ^ (n * (1 : ZMod 5).val) - w ^ (n * (-1 : ZMod 5).val)) +
      B 2 j * (w ^ (n * (2 : ZMod 5).val) - w ^ (n * (-2 : ZMod 5).val)) := by
    have hm (r) : B (-r) j = B r (-j) := by simpa using hsym r (-j)
    rw [show (univ : Finset (ZMod 5)) = {0, 1, 2, -1, -2} by decide,
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton, hm 1, hm 2, ho₁, ho₂, hZ]
    ring
  have hzero (j) : ∑ r : ZMod 5, B r j * w ^ (0 * r.val) = 0 := by rw [hf]; simp
  have hwidth := first_width w hw B hsym hzero b c h1 h2 hbc
  have hsmall : width Y ≤ 5 := by
    have hn : ∃ j, B 1 j ≠ 0 := by
      obtain ⟨j, hj⟩ := card_pos.mp ((by decide : 0 < 6).trans_eq hs₁.symm)
      exact ⟨j, (mem_filter.mp hj).2⟩
    have := ThreePrime.row_weight hn ((width_le_iff _ _).mp hwidth)
    change width Y = c at h2
    omega
  have ho (j) : Y (-j) = -Y j := by simp only [Y, hf, ho₁, ho₂]; ring
  let S : Finset (ZMod 13) := {j | B 1 j ≠ 0}
  have hm (k : ℕ) (hk : k < width Y) : ∑ j ∈ S, (j.val : K) ^ k * Y j = 0 := by
    have hdiv : (X - 1) ^ (k + 1) ∣ poly (B 1) := by
      change width Y = c at h2
      exact (pow_dvd_pow _ (by omega : k + 1 ≤ 13 - b)).trans ((width_le_iff _ _).mp hwidth)
    let m := w ^ (2 * (1 : ZMod 5).val) - w ^ (2 * (-1 : ZMod 5).val)
    have he (j) (hj : j ∈ S) : Y j = B 1 j * m := by
      unfold Y
      rw [hf, (hd j).resolve_left (mem_filter.mp hj).2, zero_mul, add_zero]
    calc
      _ = ∑ j ∈ S, (j.val : K) ^ k * B 1 j * m := by
        refine sum_congr rfl fun j hj => ?_
        rw [he j hj, mul_assoc]
      _ = ∑ j, (j.val : K) ^ k * B 1 j * m := by
        refine sum_subset (subset_univ S) fun j _ hj => ?_
        simp [show B 1 j = 0 from by simpa [S] using hj]
      _ = 0 := by rw [← Finset.sum_mul, moment _ _ hdiv, zero_mul]
  have H := shape_of_moments S hs₁ (by simp [S, odd_zero _ ho₁])
    (fun j => by simp [S, ho₁]) (determinant Y ho (hp.trans_eq h2.symm) hsmall S hm)
  obtain ⟨ε, hε, hS⟩ : ∃ ε : ZMod 13, (ε = 1 ∨ ε = -1) ∧
      S = univ.filter (fun j => j ^ 6 = ε) := by
    rcases H with h|h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, h⟩
  have H₁ (j) : B 1 j ≠ 0 ↔ j ^ 6 = ε := by
    simpa [S] using (show j ∈ S ↔ j ∈ univ.filter (fun i => i ^ 6 = ε) by rw [hS])
  let R : Finset (ZMod 13) := {j | B 2 j ≠ 0}
  have hR : R = univ.filter (fun j => j ^ 6 = -ε) := by
    apply eq_of_subset_of_card_le
    · intro j hj
      have hne := (mem_filter.mp hj).2
      have hz : j ≠ 0 := fun h => hne (h ▸ odd_zero _ ho₂)
      have he : j ^ 6 ≠ ε := fun h => (H₁ j).mpr h ((hd j).resolve_right hne)
      have hall := (by decide +kernel : ∀ i : ZMod 13, i ≠ 0 → i ^ 6 = 1 ∨ i ^ 6 = -1) j hz
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases hε with rfl|rfl
      · exact hall.resolve_left he
      · rw [neg_neg]; exact hall.resolve_right he
    · change _ ≤ weight (B 2)
      rw [hs₂]
      rcases hε with rfl|rfl <;> decide +kernel
  exact ⟨ε, hε, H₁, fun j =>
    by simpa [R] using (show j ∈ R ↔ j ∈ univ.filter (fun i => i ^ 6 = -ε) by rw [hR])⟩

end A36.Cycle65
