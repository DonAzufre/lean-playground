module

public import LeanPlayground.E17.BoxBasic

/-!
# Restricting or slicing columns of a complete instrument

Selecting distinct input columns preserves completeness. For a matrix
supported on those columns the squared Hilbert–Schmidt norm is unchanged,
and is the sum of the squared norms of its individual slices.
-/

@[expose] public noncomputable section
namespace E17.Box

open Matrix

variable {d c : ℕ} {J H L : Type}

theorem outside_card (f : Fin c ↪ Fin d) : (outside f).card = d-c := by
  have he : outside f = (Finset.univ.map f)ᶜ := by
    ext y
    simp [outside, Finset.mem_map, Set.mem_range]
  rw [he, Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

variable [Fintype J]

section Instrument
variable [Fintype L] [DecidableEq H] {B : L → Matrix J (Fin d × H) ℂ}

theorem keep_complete (f : Fin c ↪ Fin d) (hb : Complete B) :
    Complete (fun l => keep f (B l)) := by
  unfold Complete at hb ⊢
  ext ⟨x,y⟩ ⟨u,v⟩
  have he := congrArg (fun M => M (f x,y) (f u,v)) hb
  simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, keep, Matrix.of_apply] using he

theorem slice_complete (x : Fin d) (hb : Complete B) :
    Complete (fun l => slice x (B l)) := by
  unfold Complete at hb ⊢
  ext y v
  have he := congrArg (fun M => M (x,y) (x,v)) hb
  simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, Prod.mk.injEq, true_and, slice, Matrix.of_apply] using he

end Instrument

variable [Fintype H]

theorem keep_hs2 (f : Fin c ↪ Fin d) (A : Matrix J (Fin d × H) ℂ)
    (ha : ∀ i x y, x ∉ Set.range f → A i (x,y) = 0) : hs2 (keep f A) = hs2 A := by
  simp only [hs2, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, keep, Matrix.of_apply]
  congr 1
  refine Fintype.sum_of_injective f f.injective _ _ ?_ (fun _ => rfl)
  intro x hx
  simp [fun i y => ha i x y hx]

theorem slice_hs2 (f : Fin c ↪ Fin d) (A : Matrix J (Fin d × H) ℂ)
    (ha : ∀ i x y, x ∉ Set.range f → A i (x,y) = 0) :
    ∑ x : Fin c, hs2 (slice (f x) A) = hs2 A := by
  rw [← keep_hs2 f A ha]
  simp only [hs2, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type, keep, slice, Matrix.of_apply, Complex.re_sum]

end E17.Box
