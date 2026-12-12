module

public import LeanPlayground.E17.BoxBasic

/-! # Relabelling the input of a branch and summing the local masses -/

@[expose] public noncomputable section
namespace E17.Box
open Matrix

theorem total_hs2 {H J I : Type} [Fintype H] [DecidableEq H] [Fintype J] [Fintype I]
    {A : I → Matrix J H ℂ} (ha : Complete A) :
    ∑ i, hs2 (A i) = (Fintype.card H : ℝ) := by
  unfold Complete at ha
  simp only [hs2, ← Complex.re_sum, ← Matrix.trace_sum, ha, Matrix.trace_one, Complex.natCast_re]

theorem Bound.reindex {H H' : Type} [Fintype H] [DecidableEq H] [Fintype H'] [DecidableEq H']
    {k : ℕ} {b : ℝ} {R : Bi H} {S : Bi H'} {T : H → Prop} {T' : H' → Prop}
    (h : Bound k R T b) (e : H ≃ H')
    (he : ∀ x y : H × H, R x y = S (e x.1,e x.2) (e y.1,e y.2))
    (ht : ∀ x, T x ↔ T' (e x)) : Bound k S T' b := by
  intro J L _ _ _ A B ha hb s hs
  have hA : ∀ i x, ¬ T x → A.submatrix id e i x = 0 :=
    fun i x hx => ha i (e x) (mt (ht x).mpr hx)
  have hB : Complete (fun l => (B l).submatrix id e) := by
    unfold Complete at hb ⊢
    ext x y
    have hh := congrArg (fun M : Matrix H' H' ℂ => M (e x) (e y)) hb
    simpa only [Matrix.sum_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq, e.injective.eq_iff] using hh
  have hr : R = S.submatrix (e.prodCongr e) (e.prodCongr e) := by
    ext x y
    exact he x y
  have heq (l : L) : act (A.submatrix id e) ((B l).submatrix id e) R = act A (B l) S := by
    have hk : Matrix.kronecker (A.submatrix id e) ((B l).submatrix id e) =
        (Matrix.kronecker A (B l)).submatrix id (e.prodCongr e) := rfl
    rw [act, hk, hr, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, act]
  have hn : hs2 (A.submatrix id e) = hs2 A :=
    congrArg Complex.re (e.sum_comp fun x => (Aᴴ * A) x x)
  have hu := h _ _ hA hB s (fun l => by rw [heq]; exact hs l)
  rwa [hn, Fintype.card_congr e] at hu

end E17.Box
