module

public import LeanPlayground.E17.ProductTensor

/-!
# Logarithmic negativity for complete separable families

Conjugating Bob's matrices partially transposes the completeness
identity. Thus the two positive parts of the input certificate can
be pushed through the entire family even without an LOCC tree.
-/
@[expose] public noncomputable section
namespace E17
open Matrix
open scoped Kronecker ComplexOrder

theorem ProductTP.conj_right {H J I : Type} [Fintype H] [DecidableEq H]
    [Fintype J] [Fintype I] {A B : I → Matrix J H ℂ} (h : ProductTP A B) :
    ProductTP A (fun i => (B i).map (star : ℂ → ℂ)) := by
  unfold ProductTP at h ⊢
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul] at h ⊢
  ext ⟨x,y⟩ ⟨u,v⟩
  have ht := congrArg (fun T : Bi H => T (x,v) (u,y)) h
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.map_apply, star_star, Matrix.one_apply, Prod.mk.injEq] at ht ⊢
  simpa only [eq_comm (a := v) (b := y), mul_comm _ (B _ _ _)] using ht

theorem SepScoreAt.negativity {d n k : ℕ} {s : ℝ} (hd : 2 ≤ d) (h : SepScoreAt d n k s) :
    s ≤ (1 + 2 / (d:ℝ)) ^ n := by
  classical
  obtain ⟨I, O, _, _, A, B, ht, _, rfl⟩ := h
  obtain ⟨P, N, hp, hn, he, hu⟩ := copies_cost hd n
  let C := fun i => (B i).map (star : ℂ → ℂ)
  have hc : ProductTP A C := ht.conj_right
  have hb (i : I) :
      overlap (act (A i) (B i) (copies d n)) ≤
        (act (A i) (C i) P).trace.re + (act (A i) (C i) N).trace.re := by
    refine overlap_le (hp.mul_mul_conjTranspose_same _) (hn.mul_mul_conjTranspose_same _) ?_
    rw [pt_act, he]
    simp only [act, C, Matrix.mul_sub, Matrix.sub_mul]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i
  rw [Finset.sum_add_distrib, ← Complex.re_sum, ← Complex.re_sum,
    hc.sum_trace, hc.sum_trace, hu] at hsum
  refine le_trans (le_of_eq ?_) hsum
  unfold overlap
  simp only [Matrix.sum_apply, ← Complex.re_sum]
  congr 1
  exact Finset.sum_comm_cycle

end E17
