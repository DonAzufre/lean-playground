module

public import LeanPlayground.E17.Blocks

/-!
# Retaining a prescribed number of Bell pairs

The parties measure the excess registers and retain the others. Even if we
only count matching outcomes, the normalised Bell score does not decrease.
-/

@[expose] public noncomputable section
namespace E17

open Matrix
open scoped ComplexOrder

variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H]
    [DecidableEq I] [DecidableEq J] [DecidableEq H]

private def piece (R : Bi (I × J)) (i j : I) : ℝ :=
  (∑ x : J, ∑ y : J, R ((i,x),(i,x)) ((j,y),(j,y))).re

private theorem piece_bound {R : Bi (I × J)} (hr : R.PosSemidef) :
    overlap R ≤ (Fintype.card I : ℝ) * ∑ i, piece R i i := by
  let v (i : I) : ((I × J) × (I × J)) → ℂ :=
    ∑ x : J, Pi.single ((i,x),(i,x)) (1 : ℂ)
  have hv (i j : I) : (star (v i) ⬝ᵥ R *ᵥ (v j)).re = piece R i j := by
    simp only [v, piece, star_sum, Pi.star_single, star_one, Matrix.mulVec_sum,
      Matrix.mulVec_single_one, sum_dotProduct, dotProduct_sum, single_dotProduct, one_mul,
      Matrix.col_apply]
    exact congrArg Complex.re Finset.sum_comm
  have h (i j : I) : piece R i j + piece R j i ≤ piece R i i + piece R j j := by
    have h' := (Complex.nonneg_iff.mp <| hr.dotProduct_mulVec_nonneg (v i - v j)).1
    simp only [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, Complex.sub_re, hv] at h'
    linarith
  have hall := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j
  have he : overlap R = ∑ i : I, ∑ j : I, piece R i j := by
    simp only [overlap, Fintype.sum_prod_type, piece, ← Complex.re_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hs : ∑ i : I, ∑ j : I, piece R j i = ∑ i : I, ∑ j : I, piece R i j :=
    Finset.sum_comm
  rw [he]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, hs] at hall
  linarith

private theorem take_score {R : Bi (I × J)} (hr : R.PosSemidef)
    {l : ℕ} (hl : Fintype.card J = 2 ^ l) :
    ∃ t, Score l R t ∧ overlap R ≤ (Fintype.card I : ℝ) * t := by
  let s (i j : I) := if i = j then piece R i i else 0
  refine ⟨∑ i, ∑ j, s i j, ?_, ?_⟩
  · apply Score.round (A := dropLeft J) (B := fun _ => dropLeft J) (s := s)
      (drop_complete I J) (fun _ => drop_complete I J)
    intro i j
    by_cases h : i = j
    · subst j
      have hval : overlap (act (dropLeft J i) (dropLeft J i) R) = piece R i i := by
        simp [piece, overlap, act, Matrix.mul_apply, Matrix.kronecker, Fintype.sum_prod_type,
          dropLeft, ite_mul, mul_ite, apply_ite (star : ℂ → ℂ)]
      simpa only [s, ite_true, hval] using Score.done (act (dropLeft J i) (dropLeft J i) R) hl
    · simp [s, h]
      exact .giveUp _
  · simpa [s] using piece_bound hr

private theorem leaf_truncate {R : Bi H} (hr : R.PosSemidef) {l k : ℕ}
    (size : Fintype.card H = 2 ^ k) (hl : l ≤ k) :
    ∃ t, Score l R t ∧ overlap R ≤ (2 : ℝ)^(k-l) * t := by
  let e : H ≃ Fin (2^(k-l)) × Fin (2^l) := Fintype.equivOfCardEq (by
    rw [size, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_add,
      Nat.sub_add_cancel hl])
  let T := act (relabel e) (relabel e) R
  have ht : T.PosSemidef :=
    hr.mul_mul_conjTranspose_same (Matrix.kronecker (relabel e) (relabel e))
  obtain ⟨t, ht', hle⟩ := take_score ht (Fintype.card_fin (2^l))
  refine ⟨t, Score.localMap (relabel_complete e) (relabel_complete e) ht', ?_⟩
  have eq : overlap T = overlap R := by
    simp only [T, overlap, relabel_act]
    congr 1
    refine Eq.trans ?_ (e.symm.sum_comp fun i => ∑ j : H, R (i,i) (j,j))
    exact Finset.sum_congr rfl fun i _ =>
      e.symm.sum_comp fun j => R (e.symm i, e.symm i) (j,j)
  simpa only [eq, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using hle

theorem Score.truncate {R : Bi H} {k l : ℕ} {s : ℝ} (h : Score k R s)
    (hr : R.PosSemidef) (hl : l ≤ k) :
    ∃ t, Score l R t ∧ s ≤ (2 : ℝ)^(k-l) * t := by
  induction h with
  | done _ size => exact leaf_truncate hr size hl
  | giveUp => exact ⟨0, .giveUp _, by simp⟩
  | @round _ _ _ _ _ _ _ _ _ _ _ A B _ ha hb _ ih =>
    have hsub := fun i j => ih i j
      (hr.mul_mul_conjTranspose_same (Matrix.kronecker (A i) (B i j)))
    choose t hs hle using hsub
    refine ⟨_, Score.round ha hb hs, ?_⟩
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j

theorem block_truncate {d n k l : ℕ} {ε : ℝ} (hd : 2 ≤ d)
    (h : block d n k ε) (hl : l ≤ k) : block d n l ε := by
  obtain ⟨s, hs, hle⟩ := h
  obtain ⟨t, ht, hst⟩ := hs.truncate (copies_state hd n).1 hl
  refine ⟨t, ht, ?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^(k-l) by positivity)
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hl]
  exact hle.trans hst

end E17
