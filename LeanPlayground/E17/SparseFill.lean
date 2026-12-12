module

public import LeanPlayground.E17.Sparse

/-!
# Completing a row-sparse separable operation

Each deficit on the diagonal of the joint Kraus effect is filled by
reading the corresponding pair of input labels and preparing a fixed
product state. Keeping these extra outcomes can only raise the total
Bell overlap.
-/

@[expose] public noncomputable section

namespace E17
open Matrix
open scoped Kronecker ComplexOrder

private theorem single_rows {O H : Type} [DecidableEq O] [DecidableEq H]
    (z : O) (x : H) (a : ℂ) : RowSparse (Matrix.single z x a) := by
  refine ⟨fun _ => x, fun i => if z = i then a else 0, ?_⟩
  ext i j
  by_cases h : z = i <;> simp [pick, Matrix.single_apply, h]

private theorem extra_effect {O H : Type} [Fintype O] [DecidableEq O] [DecidableEq H]
    (z : O) (x : H × H) (s : ℝ) (hs : s ≤ 1) :
    let T := Matrix.single z x.1 (Real.sqrt (1-s) : ℂ) ⊗ₖ Matrix.single z x.2 (1 : ℂ)
    Tᴴ * T = Matrix.single x x (1 - (s : ℂ)) := by
  dsimp only
  rw [Matrix.single_kronecker_single, mul_one, Matrix.conjTranspose_single,
    Matrix.single_mul_single_same, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hs),
    Complex.ofReal_sub, Complex.ofReal_one]

/-- Extend a diagonal subnormalised family to a complete separable
operation while retaining row sparsity and the achieved Bell overlap. -/
theorem sparse_fill {I O H : Type} [Fintype I] [Fintype H] [DecidableEq H]
    [Fintype O] [DecidableEq O] [Nonempty O] (A B : I → Matrix O H ℂ)
    (ha : ∀ i, RowSparse (A i)) (hb : ∀ i, RowSparse (B i))
    (w : H × H → ℝ) (hw : ∀ x, w x ≤ 1)
    (he : ∑ i, (A i ⊗ₖ B i)ᴴ * (A i ⊗ₖ B i) = Matrix.diagonal (fun x => (w x : ℂ)))
    {R : Bi H} (hr : R.PosSemidef) :
    ∃ (C D : I ⊕ (H × H) → Matrix O H ℂ), ProductTP C D ∧
      (∀ i, RowSparse (C i)) ∧ (∀ i, RowSparse (D i)) ∧
      overlap (∑ i, act (A i) (B i) R) ≤ overlap (∑ i, act (C i) (D i) R) := by
  let z := Classical.arbitrary O
  let U (x : H × H) := Matrix.single z x.1 (Real.sqrt (1-w x) : ℂ)
  let V (x : H × H) := Matrix.single z x.2 (1 : ℂ)
  have hU (x : H × H) : (U x ⊗ₖ V x)ᴴ * (U x ⊗ₖ V x) = Matrix.single x x (1 - (w x : ℂ)) :=
    extra_effect z x (w x) (hw x)
  refine ⟨Sum.elim A U, Sum.elim B V, ?_, ?_, ?_, ?_⟩
  · rw [ProductTP, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, he, hU, Matrix.sum_single_eq_diagonal,
      Matrix.diagonal_add, add_sub_cancel, Matrix.diagonal_one]
  · rintro (i | x)
    · exact ha i
    · exact single_rows z x.1 _
  · rintro (i | x)
    · exact hb i
    · exact single_rows z x.2 _
  · have hpos : (∑ x, act (U x) (V x) R).PosSemidef :=
      Matrix.posSemidef_sum _ fun x _ => hr.mul_mul_conjTranspose_same (U x ⊗ₖ V x)
    rw [Fintype.sum_sum_type]
    have hadd (X Y : Bi O) : overlap (X + Y) = overlap X + overlap Y := by
      simp only [overlap, Matrix.add_apply, Finset.sum_add_distrib, Complex.add_re]
    rw [hadd]
    exact le_add_of_nonneg_right (overlap_bounds hpos).1

end E17
