module

public import LeanPlayground.A36.Flags.SparseBound
public import LeanPlayground.A36.Flags.EvenBound
public import LeanPlayground.A36.Flags.RowArithmetic
public import LeanPlayground.A36.Flags.RowSize
public import LeanPlayground.A36.Flags.RankSplit
public import LeanPlayground.A36.Flags.Two

/-!
# A stronger totient obstruction at orders divisible by three

Restrict an even vector to the positions congruent to one. On the
kernel, reflection leaves only the row of multiples of three, whose
Fourier support can use only fully occupied triples. Projection and
kernel are controlled by different trace bounds.
-/

@[expose] public noncomputable section

namespace A36.Flags

open Finset ThreePrime

private theorem full_lower {n : ℕ} [NeZero n] (ho : Odd n) (hd : 3 ∣ n)
    {S T : Finset (ZMod n)} {a : ℕ} (h : Band S T a) :
    6*a ≤ fullThree T + 3 := by
  obtain ⟨k,q,hq,hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne n) 3 (by decide)
  cases k with
  | zero => exact (hq (by simpa [hn] using hd)).elim
  | succ k =>
    rw [pow_succ, mul_comm] at hn
    subst n
    have : NeZero q := ⟨left_ne_zero_of_mul (NeZero.ne (q*(3^k*3)))⟩
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hc := ((Nat.prime_three.coprime_iff_not_dvd.mpr hq).symm).pow_right (k+1)
    rw [pow_succ] at hc
    obtain ⟨f,hf,he,hs,ht⟩ := h.space
    have hh := dimension (Nat.odd_mul.mp ho).1 (by decide : Odd 3) ⟨k,rfl⟩ hc S T h.even
      (h.sparse 3 (q*3^k) (by decide) (Nat.mul_assoc _ _ _)) f hf he hs ht
    rw [Fintype.card_fin] at hh
    have hw := excess_le_fullThree hc T
    split at hh <;> omega

variable {m : ℕ} [NeZero m] [NeZero (m*3)]

private def restrictRow (i : ZMod 3) : (ZMod (m*3) → ℂ) →ₗ[ℂ] (ZMod m → ℂ) where
  toFun f x := f (pos i x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem split_rows {S T : Finset (ZMod (m*3))} {a : ℕ} (ho : Odd m)
    (h : Band S T a) :
    ∃ r s : ℕ, r+s = a ∧
      (2:ℝ)*m*r ≤ ((row S 0).card:ℝ)*(tiles T 3).card +
        Real.sqrt ((m:ℝ)*(row S 0).card*(tiles T 3).card) ∧
      (2*m-(tiles T 1).card:ℝ)*s ≤ ((row S 1).card:ℝ)*(tiles T 1).card := by
  obtain ⟨f,hf,he,hs,ht⟩ := h.space
  let P (v : ZMod (m*3) → ℂ) := (∀ j, v (-j) = v j) ∧ (∀ j, v j ≠ 0 → j ∈ S) ∧
    (∀ j, transform v j ≠ 0 → j ∈ T)
  have hp (c : Fin a → ℂ) : P (∑ i, c i • f i) := by
    refine ⟨fun j => by simp only [Finset.sum_apply, Pi.smul_apply, he], ?_, ?_⟩
    · intro j hj
      by_contra hn
      apply hj
      rw [Finset.sum_apply]
      exact sum_eq_zero fun i _ => by simp [not_ne_iff.mp (mt (hs i j) hn)]
    · intro j hj
      by_contra hn
      apply hj
      simp only [transform, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        sum_mul, mul_assoc]
      rw [sum_comm]
      refine sum_eq_zero fun i _ => ?_
      rw [← mul_sum]
      exact mul_eq_zero_of_right _ (not_ne_iff.mp (mt (ht i j) hn))
  obtain ⟨s,r,hsr,g,v,hg,hv,h0,hg',hv'⟩ :=
    rank_split f hf (restrictRow 1) (restrictRow 0) P hp
      (fun _ hv h1 h0 => rows_ext hv.1 (congrFun h0) (congrFun h1))
  refine ⟨r,s,by rw [add_comm, hsr, Fintype.card_fin],?_,?_⟩
  · have he' (i x) : v i (pos 0 (-x)) = v i (pos 0 x) := by
      rw [pos_zero_neg, (hv i).1]
    have h' := even_bound ho (row S 0) (tiles T 3) _ hv' he'
      (fun i j hj => mem_filter.mpr ⟨mem_univ _,(hv i).2.1 _ hj⟩)
      (fun i => row_full (hv i).2.2 (hv i).1 (congrFun (h0 i)))
    rwa [Fintype.card_fin] at h'
  · have h' := sparse_bound ho (row S 1) (tiles T 1) (row_sparse h.sparse 1) _ hg'
      (fun i j hj => mem_filter.mpr ⟨mem_univ _,(hg i).2.1 _ hj⟩)
      (fun i => row_nonempty 1 (hg i).2.2)
    rwa [Fintype.card_fin] at h'

theorem Band.triple_rows {S T : Finset (ZMod (m*3))} {a : ℕ} (h : Band S T a)
    (ho : Odd m) (hm : 385 ≤ m) :
    200*a < 31*m ∧ (5005 ≤ m → 1000*a < 143*m) := by
  have ht := h.density_bound (by decide : Odd 3) (by decide) (rfl : m*3=m*3)
  have h0 := density ho (row S 0) _ (row_sparse h.sparse 0 m 1 (by omega) (one_mul m))
  have hx : 2*(row S 0).card ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < m by omega)
    nlinarith [Nat.sub_add_cancel (show 1 ≤ m by omega)]
  have hw := full_lower (ho.mul (by decide)) (dvd_mul_left 3 m) h
  rw [fullThree_eq] at hw
  have hsteps {i j : ℕ} (hij : i ≤ j) : (tiles T j).card ≤ (tiles T i).card :=
    card_le_card fun _ hh => mem_filter.mpr ⟨mem_univ _,hij.trans (mem_filter.mp hh).2⟩
  obtain ⟨r,s,hrs,hr,hs⟩ := split_rows ho h
  rw [← hrs] at hw ⊢
  apply row_arithmetic (v := (tiles T 2).card) hm _ hx _ (hsteps (by decide)) (hsteps (by decide))
    (by omega) hr hs
  · rw [row_card h.reflected,h.size]
    omega
  · rw [tiles_card]
    omega

/-- A necessary totient bound for all sufficiently large odd multiples
of three, with a stronger constant at and above 15015. -/
theorem multiple_three {n : ℕ} [NeZero n] (ho : Odd n) (hn : 1155 ≤ n)
    (h3 : 3 ∣ n) (h : Obstruction n) :
    75*n.totient < 31*n ∧ (15015 ≤ n → 375*n.totient < 143*n) := by
  obtain ⟨m,hm⟩ := h3
  rw [Nat.mul_comm] at hm
  subst n
  have : NeZero m := ⟨by omega⟩
  obtain ⟨S,T,U,Y,a,b,hS,hU,_,he⟩ := h
  have hx := hS.triple_rows (Nat.odd_mul.mp ho).1 (by omega)
  have hy := hU.triple_rows (Nat.odd_mul.mp ho).1 (by omega)
  omega

end A36.Flags
