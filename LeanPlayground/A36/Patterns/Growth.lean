module

public import LeanPlayground.A36.Patterns.Labels
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.ZMod.Basic

/-!
# Necessary conditions for the extreme labels on cycles

Let the smallest and largest values be `L` and `M`, and put `R = M / L`.
In a residue class modulo `d` with product one, let `H` count maxima and
`J` count minima. Multiplying the factors `v i / L` or `M / v i` and
raising to the power `d` gives

* `R ^ (d * H) ≤ (1 / L) ^ n`
* `R ^ (d * J) ≤ M ^ n`

Both bounds are strict if there is any intermediate value in the row.
The right sides multiply to `R ^ n`, even for rows with different moduli.
This yields the integer grid in `survives` in any ordered value group.
For the other filter, a single jump would be the only nonzero term in a
vanishing convolution sum.
-/

@[expose] public section

namespace A36.Patterns

open Mark Finset

variable {n : ℕ} {D : List ℕ} {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

/-- On the grid with denominator (2 * n), an open lower endpoint needs one
extra unit while a closed one may be attained. The exponent lives on
the coarser grid with denominator n. -/
private def endpoint (R A : Γ) (k : ℕ) : Prop :=
  ∃ e : ℕ, R ^ e ≤ A ∧ k ≤ 2 * e + 1 ∧ (R ^ e = A → k ≤ 2 * e)

private theorem endpoint_sum {R A B : Γ} {k l : ℕ} (hR : 1 < R)
    (hAB : A * B = R ^ n) (hk : endpoint R A k) (hl : endpoint R B l) :
    k + l ≤ (2 * n) := by
  obtain ⟨x, hA, hk, hk'⟩ := hk
  obtain ⟨y, hB, hl, hl'⟩ := hl
  have hxy : x + y ≤ n := by
    apply (pow_le_pow_iff_right₀ hR).mp
    rw [pow_add, ← hAB]
    exact mul_le_mul hA hB zero_le zero_le
  have hpos : 0 < R := zero_lt_one.trans hR
  rcases hxy.eq_or_lt with he | he
  · rw [← he, pow_add] at hAB
    rcases hA.eq_or_lt with ha | ha
    · rcases hB.eq_or_lt with hb | hb
      · specialize hk' ha
        specialize hl' hb
        omega
      · rw [← ha] at hAB
        exact ((mul_lt_mul_of_pos_left hb (pow_pos hpos x)).ne hAB.symm).elim
    · have hlt := (mul_lt_mul_of_pos_right ha (pow_pos hpos y)).trans_le
        (mul_le_mul_of_nonneg_left hB zero_le)
      exact (hlt.ne hAB.symm).elim
  · omega

private theorem count_range (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (List.range n).countP (fun i => decide (P i)) = #{i ∈ range n | P i} := by
  rw [← List.Nodup.card_eq_countP List.nodup_range]
  rw [show (List.range n).toFinset = range n by ext; simp]

/-- Compare a row with the product contributed by its extreme terms. The strict
inequality contributed by any intermediate entry survives taking powers. -/
private theorem row_endpoint (s : Labels n) {d : ℕ} (hd : 0 < d) (r : ℕ) (m : Mark)
    {R A : Γ} (hR : 1 < R) (w : ℕ → Γ)
    (hprod : (∏ j ∈ range (n / d), w j) ^ d = A)
    (hw : ∀ j, 1 ≤ w j)
    (hex : ∀ j, s (fold n (r + d * j)) = m → w j = R)
    (hm : ∀ j, s (fold n (r + d * j)) = mid → s (fold n (r + d * j)) ≠ m ∧ 1 < w j) :
    endpoint R A (bound s d r m) := by
  let xs := range (n / d)
  let u (j : ℕ) := if s (fold n (r + d * j)) = m then R else 1
  have hu (j) (_ : j ∈ xs) : 0 < u j := by
    unfold u
    split
    · exact zero_lt_one.trans hR
    · exact zero_lt_one
  have hle (j) (_ : j ∈ xs) : u j ≤ w j := by
    unfold u
    split
    · rename_i h
      exact (hex j h).ge
    · exact hw j
  let c := (group n d r).countP fun i => decide (s i = m)
  have hcount : R ^ (d * c) = (∏ j ∈ xs, u j) ^ d := by
    have he : c = #{j ∈ xs | s (fold n (r + d * j)) = m} := by
      unfold c group
      rw [List.countP_map]
      exact count_range _ (fun j => s (fold n (r + d * j)) = m)
    rw [Nat.mul_comm, pow_mul, he]
    unfold u
    rw [← prod_filter, prod_const]
  refine ⟨d * c, ?_, ?_, ?_⟩
  · rw [hcount, ← hprod]
    exact pow_le_pow_left₀ zero_le (prod_le_prod₀ (fun i hi => (hu i hi).le) hle) _
  · unfold bound
    rw [Nat.mul_assoc]
    split
    · exact le_rfl
    · exact Nat.le_succ _
  · intro he
    unfold bound
    rw [Nat.mul_assoc]
    split
    · rename_i hopen
      obtain ⟨i, hi, him⟩ := hopen
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
      obtain ⟨hne, hgt⟩ := hm j him
      have huj : u j < w j := by simpa [u, hne] using hgt
      have hlt := prod_lt_prod₀ hu hle ⟨j, mem_range.mpr (List.mem_range.mp hj), huj⟩
      rw [hcount, ← hprod] at he
      exact ((pow_lt_pow_left₀ hlt zero_le hd.ne').ne he).elim
    · exact le_rfl

private theorem common_grid (hne : D ≠ []) (facts : ∀ d ∈ D, 0 < d ∧ (n / d) * d = n) (s : Labels n)
    (h : ∀ d ∈ D, ∀ r < d, ∀ d' ∈ D, ∀ r' < d',
      bound s d r high + bound s d' r' low ≤ (2 * n)) :
    ∃ k ∈ List.range (2 * n + 1), ∀ d ∈ D, ∀ r ∈ List.range d,
      bound s d r high ≤ k ∧ bound s d r low ≤ (2 * n) - k := by
  let ds := D.toFinset
  let best (d : ℕ) := (range d).sup fun r => bound s d r high
  obtain ⟨d, hd, hD⟩ := exists_mem_eq_sup ds ((List.toFinset_nonempty_iff D).mpr hne) best
  have hd' := List.mem_toFinset.mp hd
  have hpos := (facts d hd').1
  obtain ⟨r, hr, he⟩ := exists_mem_eq_sup (range d)
    ⟨0, mem_range.mpr hpos⟩ (fun r => bound s d r high)
  have hk := h d hd' r (mem_range.mp hr)
  refine ⟨bound s d r high, List.mem_range.mpr ?_, ?_⟩
  · have := hk d hd' r (mem_range.mp hr)
    omega
  intro d' hd'' r' hr'
  refine ⟨?_, Nat.le_sub_of_add_le' (hk d' hd'' r' (List.mem_range.mp hr'))⟩
  have hle : best d' ≤ ds.sup best := Finset.le_sup (List.mem_toFinset.mpr hd'')
  rw [hD] at hle
  rw [← he]
  exact (Finset.le_sup (f := fun r => bound s d' r high)
    (mem_range.mpr (List.mem_range.mp hr'))).trans hle


private theorem fold_nat (i : ℕ) : fold n (i : ZMod n).val = fold n i := by
  simp [fold, ZMod.val_natCast]

private theorem grid_of_rows (hne : D ≠ []) (facts : ∀ d ∈ D, 0 < d ∧ (n / d) * d = n)
    (v : ZMod n → Γ) (L M : Γ)
    (hL : L ≠ 0) (hlt : L < M) (hmin : ∀ i, L ≤ v i) (hmax : ∀ i, v i ≤ M)
    (hprod : ∀ d ∈ D, ∀ r < d, ∏ j ∈ range (n / d), v (↑(r + j * d)) = 1)
    (s : Labels n) (hlow : ∀ i : ZMod n, s (fold n i.val) = low ↔ v i = L)
    (hhigh : ∀ i : ZMod n, s (fold n i.val) = high ↔ v i = M) :
    ∃ k ∈ List.range (2 * n + 1), ∀ d ∈ D, ∀ r ∈ List.range d,
      bound s d r high ≤ k ∧ bound s d r low ≤ (2 * n) - k := by
  have hR := (one_lt_div₀ hL.pos).mpr hlt
  have hv (i) : 0 < v i := hL.pos.trans_le (hmin i)
  have hl (i : ℕ) : s (fold n i) = low ↔ v i = L := by
    rw [← hlow, fold_nat]
  have hh (i : ℕ) : s (fold n i) = high ↔ v i = M := by
    rw [← hhigh, fold_nat]
  have hp (d : ℕ) (hd : d ∈ D) (r : ℕ) (hr : r < d) :
      ∏ j ∈ range (n / d), v (↑(r + d * j)) = 1 := by
    simpa only [Nat.mul_comm d] using hprod d hd r hr
  apply common_grid hne facts
  intro d hd r hr d' hd' r' hr'
  apply endpoint_sum hR (A := (1 / L) ^ n) (B := M ^ n)
  · rw [← mul_pow, one_div, mul_comm, div_eq_mul_inv]
  · apply row_endpoint s (facts d hd).1 r high hR (fun j => v (↑(r + d * j)) / L)
    · rw [prod_div_distrib, hp d hd r hr, prod_const, card_range, one_div,
        ← inv_pow, ← pow_mul, (facts d hd).2, one_div]
    · exact fun _ => (one_le_div₀ hL.pos).mpr (hmin _)
    · exact fun j hj => congrArg (· / L) ((hh _).mp hj)
    · intro j hj
      refine ⟨by simp [hj], (one_lt_div₀ hL.pos).mpr ((hmin _).lt_of_ne ?_)⟩
      intro he
      have := (hl _).mpr he.symm
      simp [hj] at this
  · apply row_endpoint s (facts d' hd').1 r' low hR (fun j => M / v (↑(r' + d' * j)))
    · rw [prod_div_distrib, hp d' hd' r' hr', prod_const, card_range, div_one,
        ← pow_mul, (facts d' hd').2]
    · exact fun _ => (one_le_div₀ (hv _)).mpr (hmax _)
    · exact fun j hj => congrArg (M / ·) ((hl _).mp hj)
    · intro j hj
      refine ⟨by simp [hj], (one_lt_div₀ (hv _)).mpr ((hmax _).lt_of_ne ?_)⟩
      intro he
      have := (hh _).mpr he
      simp [hj] at this

variable [NeZero n]

private theorem no_single_jump {K : Type*} [Field K] (s : Labels n) (f g : ZMod n → K)
    (hf : ∀ i : ZMod n, f i ≠ 0 ↔ s (fold n i.val) = high)
    (hg : ∀ i : ZMod n, g i ≠ 0 ↔ s (fold n i.val) = low)
    (hconv : ∀ r, ∑ j, f (j + r) * g j = 0) (r : ℕ) : jumps s r ≠ 1 := by
  intro hj
  unfold jumps at hj
  rw [count_range] at hj
  obtain ⟨a, ha⟩ := card_eq_one.mp hj
  have hmem (j : ℕ) : j < n ∧ f (↑j + ↑r) * g j ≠ 0 ↔ j = a := by
    rw [← mem_singleton, ← ha, mem_filter, mem_range, mul_ne_zero_iff, hf, hg,
      ← Nat.cast_add, fold_nat, fold_nat, and_comm (a := s (fold n (j + r)) = high)]
  have hzero := hconv (↑r)
  rw [sum_eq_single_of_mem (↑a) (mem_univ _) ?_] at hzero
  · exact ((hmem a).mpr rfl).2 hzero
  · intro b _ hne
    by_contra h
    have hlt : ∀ i : ZMod n, i.val < n := ZMod.val_lt
    have hcast : ∀ i : ZMod n, (i.val : ZMod n) = i := ZMod.natCast_zmod_val
    have hab := (hmem b.val).mp ⟨hlt b, by rwa [hcast]⟩
    exact hne ((hcast b).symm.trans (congrArg Nat.cast hab))

/-- Equal row products and vanishing convolution imply both finite
filters for the extreme-growth labels. -/
theorem survives_of_extrema {K : Type*} [Field K]
    (hne : D ≠ []) (facts : ∀ d ∈ D, 0 < d ∧ (n / d) * d = n) (v : ZMod n → Γ) (L M : Γ)
    (hL : L ≠ 0) (hlt : L < M) (hmin : ∀ i, L ≤ v i) (hmax : ∀ i, v i ≤ M)
    (hprod : ∀ d ∈ D, ∀ r < d, ∏ j ∈ range (n / d), v (↑(r + j * d)) = 1)
    (s : Labels n) (hlow : ∀ i : ZMod n, s (fold n i.val) = low ↔ v i = L)
    (hhigh : ∀ i : ZMod n, s (fold n i.val) = high ↔ v i = M)
    (f g : ZMod n → K) (hf : ∀ i, f i ≠ 0 ↔ v i = M) (hg : ∀ i, g i ≠ 0 ↔ v i = L)
    (hf' : ∃ i, f i ≠ 0) (hg' : ∃ i, g i ≠ 0) (hconv : ∀ r, ∑ j, f (j + r) * g j = 0) :
    survives D s := by
  have highF (i) := (hf i).trans (hhigh i).symm
  have lowG (i) := (hg i).trans (hlow i).symm
  obtain ⟨a, ha⟩ := hf'
  obtain ⟨b, hb⟩ := hg'
  exact ⟨⟨_, (lowG b).mp hb⟩, ⟨_, (highF a).mp ha⟩,
    fun _ _ => no_single_jump s f g highF lowG hconv _,
    grid_of_rows hne facts v L M hL hlt hmin hmax hprod s hlow hhigh⟩

end A36.Patterns
