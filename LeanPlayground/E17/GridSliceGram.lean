module

public import LeanPlayground.E17.GridViable

/-!
# Product form of an effect with a missing symbol

Fix a nonzero slice on one party. If each slice on the opposite party
has a Gram matrix proportional to that fixed Gram matrix, polarization
gives a tensor product for the opposite party's entire effect. A nonzero
diagonal entry selects a positive semidefinite first factor.
-/

@[expose] public noncomputable section
namespace E17.Grid
open Matrix Wedge
open scoped ComplexOrder

variable {H K : Type} [Fintype H] [Fintype K] {t : Bool}
    {V : Matrix H Site ℂ} {C : Matrix K (Fin 3) ℂ}

private def sectionMap (t : Bool) (V : Matrix H Site ℂ) (k : Fin 3) : Matrix H (Fin 3) ℂ :=
  Matrix.of fun i j => V i (coord t j k)

private theorem section_gram (t : Bool) (V : Matrix H Site ℂ) (k l : Fin 3) (b : SymbolVec) :
    star b ⬝ᵥ ((sectionMap t V k)ᴴ * sectionMap t V l) *ᵥ b =
      ((slice t V b)ᴴ * slice t V b) k l := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Pi.star_apply]
  rfl

private theorem pivot (hc : C ≠ 0) : ∃ p : Fin 3, (Cᴴ * C) p p ≠ 0 := by
  by_contra! hz
  apply hc
  ext i j
  have hh : star (C.col j) ⬝ᵥ C.col j = 0 := by
    simpa only [dotProduct, Matrix.col_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply] using hz j
  exact congrFun (dotProduct_star_self_eq_zero.mp hh) i

theorem product_gram (hc : C ≠ 0) (hf : ∀ b, Fit (slice t V b) C) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℂ, M.PosSemidef ∧
      ∀ i j k l, (Vᴴ * V) (coord t i k) (coord t j l) = M i j * (Cᴴ * C) k l := by
  obtain ⟨p,hp⟩ := pivot hc
  let M := ((Cᴴ * C) p p)⁻¹ • ((sectionMap t V p)ᴴ * sectionMap t V p)
  have hm : M.PosSemidef :=
    (posSemidef_conjTranspose_mul_self _).smul
      (inv_nonneg.mpr (posSemidef_conjTranspose_mul_self C).diag_nonneg)
  refine ⟨M, hm, fun i j k l => ?_⟩
  have he : (sectionMap t V k)ᴴ * sectionMap t V l = (Cᴴ * C) k l • M := by
    apply sub_eq_zero.mp
    apply quadratic_zero
    intro b
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      section_gram, smul_eq_mul]
    unfold M
    rw [Matrix.smul_mulVec, dotProduct_smul, section_gram, smul_eq_mul]
    by_cases hz : slice t V b = 0
    · simp [hz]
    obtain ⟨r,_,hr⟩ := (hf b).gram hz hc
    rw [hr, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  have hij := congrArg (fun N : Matrix (Fin 3) (Fin 3) ℂ => N i j) he
  rw [mul_comm]
  exact hij

theorem missing_product [DecidableEq H] {U : Matrix H Site ℂ} {S : Bi (Fin 2)}
    {a : SymbolVec} (h : Run (Fin 2) (act U V (copies 3 2)) S)
    (he : S.trace.re * 2 = overlap S) (hz : slice t V a = 0) (hu : slice t U a ≠ 0) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℂ, M.PosSemidef ∧
      ∀ i j k l, (Vᴴ * V) (coord t i k) (coord t j l) =
        M i j * ((slice t U a)ᴴ * slice t U a) k l :=
  product_gram hu fun _ => (slices h he (.inr hz)).swap

omit [Fintype H] in
theorem has_slice (t : Bool) (hv : V ≠ 0) : ∃ u, slice t V u ≠ 0 := by
  by_contra! hz
  apply hv
  ext i ⟨x,y,⟨⟩⟩
  change V i (x,y,()) = 0
  cases t
  · simpa [slice, coord, Pi.single_apply] using
      congrArg (fun M : Matrix H (Fin 3) ℂ => M i x) (hz (Pi.single y 1))
  · simpa [slice, coord, Pi.single_apply] using
      congrArg (fun M : Matrix H (Fin 3) ℂ => M i y) (hz (Pi.single x 1))

omit [Fintype H] in
theorem slice_flip (t : Bool) (V : Matrix H Site ℂ) (b : SymbolVec) (x : Fin 3) :
    (slice (!t) V b).col x = slice t V (Pi.single x 1) *ᵥ b := by
  funext i
  cases t <;> simp [slice, coord, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem other_kernel (hc : C ≠ 0) (hv : V ≠ 0) (hf : ∀ u, Fit (slice t V u) C) :
    ∃ b : SymbolVec, b ≠ 0 ∧ slice (!t) V b = 0 ∧ C *ᵥ b = 0 := by
  obtain ⟨u,hu⟩ := has_slice t hv
  obtain ⟨_,b,hb,hbc⟩ := (((hf u).1.swap.resolve_left hc).resolve_left hu)
  refine ⟨b,hb,?_,hbc⟩
  ext i x
  have hz : (slice (!t) V b).col x = 0 := by
    rw [slice_flip]
    rcases (hf (Pi.single x 1)).1 with h|h|⟨h,_⟩
    · rw [h, Matrix.zero_mulVec]
    · exact (hc h).elim
    · exact (h b).mpr hbc
  exact congrFun hz i

/-- If the opposite slice survives, a nonzero operator missing a symbol
on one copy must also miss a nonzero symbol on the other copy. -/
theorem missing_other [DecidableEq H] {U : Matrix H Site ℂ} {S : Bi (Fin 2)}
    {a : SymbolVec} (h : Run (Fin 2) (act U V (copies 3 2)) S)
    (he : S.trace.re * 2 = overlap S) (hz : slice t V a = 0) (hu : slice t U a ≠ 0)
    (hv : V ≠ 0) :
    ∃ b : SymbolVec, b ≠ 0 ∧ slice (!t) V b = 0 ∧ slice t U a *ᵥ b = 0 :=
  other_kernel hu hv fun _ => (slices h he (.inr hz)).swap

end E17.Grid
