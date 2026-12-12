module

public import LeanPlayground.A36.FiveRows.Width
public import LeanPlayground.A36.FiveThree.Single
public import LeanPlayground.A36.ThreePrime.Rows

/-! # Zero mode on the five-by-p grid

When the zeroth mode vanishes, each occupied column contains a pair
of opposite coefficients. Combining two reflected nonzero modes
isolates exactly the pairs whose row sum avoids a chosen value.
-/

@[expose] public section

namespace A36.FiveRows

open Finset FiveThree PrimePower Polynomial
open scoped Classical

variable {K : Type*} [Field K] {p : ℕ} [NeZero p]

private theorem restrict_sum (x : ZMod 5 → K) (y : ZMod 5 → K)
    (hy : ∀ r, x r = 0 → y r = 0) :
    ∑ r, y r = ∑ r ∈ univ.filter (fun i => x i ≠ 0), y r := by
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  exact hy _ (by simpa using hi)

private theorem no_single (x : ZMod 5 → K) (h : ∑ r, x r = 0) : weight x ≠ 1 := by
  intro hs
  obtain ⟨r, hr⟩ := card_eq_one.mp hs
  rw [restrict_sum x x (fun _ => id), hr, sum_singleton] at h
  have hmem : r ∈ univ.filter (fun i => x i ≠ 0) := by rw [hr]; simp
  exact (mem_filter.mp hmem).2 h

private theorem pair (x : ZMod 5 → K) (hc : weight x ≤ 2)
    (h : ∑ r, x r = 0) (hx : ∃ i, x i ≠ 0) :
    ∃ r s, r ≠ s ∧ univ.filter (fun i => x i ≠ 0) = {r, s} ∧
      x r ≠ 0 ∧ x s ≠ 0 ∧ x s = -x r := by
  obtain ⟨i, hi⟩ := hx
  have hpos : 0 < weight x := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hne := no_single x h
  have he : weight x = 2 := by omega
  obtain ⟨r, s, hrs, heq⟩ := card_eq_two.mp he
  have hh (k) : x k ≠ 0 ↔ k = r ∨ k = s := by
    have hm : x k ≠ 0 ↔ k ∈ univ.filter (fun i => x i ≠ 0) := by simp
    rw [hm, heq, mem_insert, mem_singleton]
  rw [restrict_sum x x (fun _ => id), heq, sum_pair hrs, add_comm] at h
  exact ⟨r, s, hrs, heq, (hh r).mpr (.inl rfl), (hh s).mpr (.inr rfl),
    add_eq_zero_iff_eq_neg.mp h⟩

omit [NeZero p] in
private theorem center [CharP K p] (hp : 2 < p) (x : ZMod 5 → K) (hc : weight x ≤ 2)
    (h : ∑ r, x r = 0) (hs : ∀ r, x (-r) = x r) : ∀ r, x r = 0 := by
  intro i
  by_contra hi
  obtain ⟨r, s, hrs, he, hr, hs', hneg⟩ := pair x hc h ⟨i, hi⟩
  have hm (k) (hk : x k ≠ 0) : -k = r ∨ -k = s := by
    have hmem : -k ∈ univ.filter (fun i => x i ≠ 0) := by simp [hs, hk]
    rwa [he, mem_insert, mem_singleton] at hmem
  have hsym : -r = s := by
    rcases hm r hr with h1|h1
    · rcases hm s hs' with h2|h2
      · rw [← h2, neg_neg]
      · have hf : ∀ a b : ZMod 5, -a = a → -b = b → a = b := by decide
        exact False.elim (hrs (hf r s h1 h2))
    exact h1
  have h2 : (2 : K) ≠ 0 := by
    exact_mod_cast (mt (CharP.cast_eq_zero_iff K p 2).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp))
  have hr0 : 2 * x r = 0 := by
    have hh := hs r
    rw [hsym, hneg] at hh
    rw [two_mul]
    exact add_eq_zero_iff_eq_neg.mpr hh.symm
  exact mul_ne_zero h2 hr hr0

private theorem detected {w : K} (hw : IsPrimitiveRoot w 5) (x : ZMod 5 → K)
    (hc : weight x ≤ 2) (h : ∑ r, x r = 0) (l : ZMod 5) (hl : l ≠ 0) (t : ZMod 5) :
    (∑ r, x r * chi hw (l * r)) + chi hw (l * t) * (∑ r, x r * chi hw (-l * r)) ≠ 0 ↔
      ∃ r s, x r ≠ 0 ∧ x s ≠ 0 ∧ r ≠ s ∧ r + s ≠ t := by
  by_cases hx : ∃ i, x i ≠ 0
  case neg =>
    push Not at hx
    simp [hx]
  obtain ⟨r, s, hrs, he, hr, hs, hneg⟩ := pair x hc h hx
  have hh (k) : x k ≠ 0 ↔ k = r ∨ k = s := by
    have hm : x k ≠ 0 ↔ k ∈ univ.filter (fun i => x i ≠ 0) := by simp
    rw [hm, he, mem_insert, mem_singleton]
  have hiff : (∃ a b, x a ≠ 0 ∧ x b ≠ 0 ∧ a ≠ b ∧ a + b ≠ t) ↔ r + s ≠ t := by
    refine ⟨?_, fun hne => ⟨r, s, hr, hs, hrs, hne⟩⟩
    rintro ⟨a, b, ha, hb, hab, ht⟩
    rcases (hh a).mp ha with rfl | rfl <;> rcases (hh b).mp hb with rfl | rfl
    · contradiction
    · exact ht
    · rwa [add_comm]
    · contradiction
  have hsum (u : ZMod 5) :
      (∑ i, x i * chi hw (u * i)) = x r * (chi hw (u * r) - chi hw (u * s)) := by
    rw [restrict_sum x _ (fun i hi => by rw [hi, zero_mul]), he, sum_pair hrs, hneg]
    ring
  have hinj : Function.Injective (chi hw) := by
    intro a b h
    exact ZMod.val_injective 5 (hw.pow_inj a.val_lt b.val_lt h)
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let q := chi hw (l * (t - (r + s)))
  have hq : 1 - q ≠ 0 ↔ r + s ≠ t := by
    rw [sub_ne_zero, ← AddChar.map_zero_eq_one (chi hw)]
    change chi hw 0 ≠ chi hw (l * (t - (r + s))) ↔ _
    rw [Ne, hinj.eq_iff, eq_comm, mul_eq_zero, or_iff_right hl, sub_eq_zero, eq_comm]
  have h1 : chi hw (l * t) * chi hw (-l * r) = q * chi hw (l * s) := by
    dsimp only [q]
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have h2 : chi hw (l * t) * chi hw (-l * s) = q * chi hw (l * r) := by
    dsimp only [q]
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hne : chi hw (l * r) - chi hw (l * s) ≠ 0 :=
    sub_ne_zero.mpr fun h => hrs (mul_left_cancel₀ hl (hinj h))
  rw [hiff, hsum, hsum, mul_left_comm (chi hw (l * t)), mul_sub (chi hw (l * t)), h1, h2]
  rw [show x r * (chi hw (l * r) - chi hw (l * s)) + x r * (q * chi hw (l * s) - q * chi hw (l * r)) =
      x r * (chi hw (l * r) - chi hw (l * s)) * (1 - q) by ring]
  simp [hne, hr, hq]

private theorem sum_bound [Fact p.Prime] [CharP K p] (u v : ZMod p → K)
    (h : width u = width v) (q : K) :
    weight (fun j => u j + q * v j) = 0 ∨
      p + 1 ≤ weight (fun j => u j + q * v j) + width u := by
  by_cases hx : ∃ j, u j + q * v j ≠ 0
  · right
    apply ThreePrime.row_weight hx
    have he : poly (fun j => u j + q * v j) = poly u + C q * poly v := by
      simp only [poly, map_add, map_mul, add_mul, sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [he]
    exact dvd_add ((width_le_iff u _).mp le_rfl)
      (dvd_mul_of_dvd_right ((width_le_iff v _).mp h.ge) _)
  push Not at hx
  left
  simp [weight, hx]

/-- When mode zero vanishes, occupied columns are pairs off the central
column. Removing all pairs of a given row sum still gives either empty
support or the lower bound associated to every nonzero mode. -/
theorem zero [Fact p.Prime] [CharP K p] (hp : 2 < p) (w : K) (hw : IsPrimitiveRoot w 5)
    (B : ZMod 5 → ZMod p → K) (A : ZMod 5 → ℕ)
    (hA : ∀ l, A l = width (fun j => ∑ r : ZMod 5, B r j * w ^ (l.val * r.val)))
    (hcol : ∀ j, weight (fun r => B r j) ≤ 2)
    (hsym : ∀ r j, B (-r) (-j) = B r j) (ha : A 0 = 0) :
    (∀ r, B r 0 = 0) ∧ (∀ j, weight (fun r => B r j) ≠ 1) ∧
      (∀ l : ZMod 5, l ≠ 0 → ∀ t : ZMod 5,
        let m := #{j | ∃ r s, B r j ≠ 0 ∧ B s j ≠ 0 ∧ r ≠ s ∧ r + s ≠ t}
        m = 0 ∨ p + 1 ≤ m + A l) := by
  have hsum (j : ZMod p) : ∑ r, B r j = 0 := by
    rw [hA, width_zero_iff] at ha
    simpa using ha j
  refine ⟨center hp (fun r => B r 0) (hcol 0) (hsum 0) (fun r => by simpa using hsym r 0),
    fun j => no_single _ (hsum j), fun l hl t => ?_⟩
  let F (k : ZMod 5) (j : ZMod p) := ∑ r, B r j * chi hw (k * r)
  have hneg : F (-l) = fun j => F l (-j) := by
    funext j
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun r => ?_
    rw [Equiv.neg_apply, hsym, neg_mul, mul_neg]
  have hwidth : width (F l) = width (F (-l)) := by rw [hneg, width_neg]
  have h := sum_bound (F l) (F (-l)) hwidth (chi hw (l * t))
  have he : weight (fun j => F l j + chi hw (l * t) * F (-l) j) =
      #{j | ∃ r s, B r j ≠ 0 ∧ B s j ≠ 0 ∧ r ≠ s ∧ r + s ≠ t} := by
    exact congrArg Finset.card (filter_congr (fun j _ =>
      detected hw (fun r => B r j) (hcol j) (hsum j) l hl t))
  have hA' : A l = width (F l) := by simpa only [F, chi_mul hw] using hA l
  rw [he, ← hA'] at h
  exact h

end A36.FiveRows
