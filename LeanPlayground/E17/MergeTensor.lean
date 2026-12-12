module

public import LeanPlayground.E17.MergeBasic
public import LeanPlayground.E17.MergeMasks

/-!
# Tensor powers of the conditional spectral projections

We only need the mass of the omitted masks on each allowed input word.
Working pointwise avoids introducing an ambient purification space.
-/

@[expose] public noncomputable section
namespace E17.Merge
open Matrix

variable {H J L : Type} {n : ℕ}

def tens (A : Fin n → Matrix H J ℝ) : Matrix (Fin n → H) (Fin n → J) ℝ :=
  Matrix.of fun i j => ∏ t, A t (i t) (j t)

def pureVec (x : Fin n → H → ℝ) (i : Fin n → H) : ℝ := ∏ t, x t (i t)

theorem tens_transpose (A : Fin n → Matrix H J ℝ) :
    (tens A)ᵀ = tens (fun t => (A t)ᵀ) := rfl

theorem tens_mul [Fintype J] (A : Fin n → Matrix H J ℝ) (B : Fin n → Matrix J L ℝ) :
    tens A * tens B = tens (fun t => A t * B t) := by
  ext i j
  simp only [tens, Matrix.mul_apply, of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => J)
    (fun t k => A t (i t) k * B t k (j t))).symm

theorem tens_mulVec [Fintype J] (A : Fin n → Matrix H J ℝ) (x : Fin n → J → ℝ) :
    tens A *ᵥ pureVec x = pureVec (fun t => A t *ᵥ x t) := by
  funext i
  simp only [tens, pureVec, mulVec, dotProduct, of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => J)
    (fun t k => A t (i t) k * x t k)).symm

variable [Fintype H]

theorem tens_trace (A : Fin n → Matrix H H ℝ) :
    trace (tens A) = ∏ t, trace (A t) :=
  (Fintype.prod_sum (κ := fun _ : Fin n => H) (fun t i => A t i i)).symm

theorem pure_dot (v w : Fin n → H → ℝ) :
    pureVec v ⬝ᵥ pureVec w = ∏ t, v t ⬝ᵥ w t := by
  simp only [pureVec, dotProduct, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => H) (fun t i => v t i * w t i)).symm

theorem energy_dot (v : H → ℝ) : energy v = v ⬝ᵥ v := by
  simp only [energy, sq, dotProduct]

theorem energy_pure (v : Fin n → H → ℝ) (hv : ∀ t, energy (v t) = 1) :
    energy (pureVec v) = 1 := by
  rw [energy_dot, pure_dot]
  simp only [← energy_dot, hv, Finset.prod_const_one]

theorem projection_energy (P : Matrix H H ℝ) (hs : Pᵀ = P) (hi : P * P = P) (v : H → ℝ) :
    energy (v - P *ᵥ v) = energy v - v ⬝ᵥ (P *ᵥ v) := by
  have h := Matrix.dotProduct_transpose_mulVec P v (P *ᵥ v)
  rw [hs, mulVec_mulVec, hi] at h
  rw [energy_dot, energy_dot, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_comm (P *ᵥ v) v, ← h, sub_self, sub_zero]

theorem partial_iso [Fintype L] (W : Matrix L H ℝ)
    (hi : (Wᵀ * W) * (Wᵀ * W) = Wᵀ * W) : Contractive W := by
  intro v
  have h := energy_nonneg (v - (Wᵀ * W) *ᵥ v)
  rw [projection_energy _ (by rw [transpose_mul, transpose_transpose]) hi, ← mulVec_mulVec,
    dotProduct_transpose_mulVec, ← energy_dot] at h
  exact sub_nonneg.mp h

theorem tens_contractive [Fintype L] (W : Fin n → Matrix L H ℝ)
    (hw : ∀ t, ((W t)ᵀ * W t) * ((W t)ᵀ * W t) = (W t)ᵀ * W t) :
    Contractive (tens W) := by
  apply partial_iso
  simp only [tens_transpose, tens_mul, hw]

variable (P : Fin n → Bool → Matrix H H ℝ)

def sector (b : Fin n → Bool) := tens (fun t => P t (b t))

def typicalProj (S : Finset (Fin n → Bool)) := ∑ b ∈ S, sector P b

theorem sector_mul
    (hi : ∀ t b c, P t b * P t c = if b = c then P t b else 0) (b c : Fin n → Bool) :
    sector P b * sector P c = if b = c then sector P b else 0 := by
  rw [sector, sector, tens_mul]
  split
  · subst c
    simp only [hi, ↓reduceIte]
  · next h =>
    obtain ⟨i, hne⟩ := Function.ne_iff.mp h
    ext x y
    rw [tens, of_apply, Matrix.zero_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [hi, ite_eq_right hne, Matrix.zero_apply]

variable (S : Finset (Fin n → Bool))

omit [Fintype H] in
theorem typicalProj_symm (hs : ∀ t b, (P t b)ᵀ = P t b) :
    (typicalProj P S)ᵀ = typicalProj P S := by
  simp only [typicalProj, sector, transpose_sum, tens_transpose, hs]

theorem typicalProj_idem (hi : ∀ t b c, P t b * P t c = if b = c then P t b else 0) :
    typicalProj P S * typicalProj P S = typicalProj P S := by
  rw [typicalProj, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro b hb
  simp [Matrix.mul_sum, sector_mul P hi, hb]

theorem typicalProj_mass {d : ℕ} (hs : ∀ t b, (P t b)ᵀ = P t b)
    (hi : ∀ t b c, P t b * P t c = if b = c then P t b else 0)
    (ht : ∀ t b, trace (P t b) = if b then (d : ℝ) - 2 else 1) :
    mass (typicalProj P S) = ∑ b ∈ S, maskCost d b := by
  have hm (Q : Matrix (Fin n → H) (Fin n → H) ℝ) : mass Q = trace (Q * Qᵀ) := by
    simp only [mass, trace, diag_apply, Matrix.mul_apply, transpose_apply, sq]
  rw [hm, typicalProj_symm P S hs, typicalProj_idem P S hi, typicalProj, trace_sum]
  simp only [sector, tens_trace, ht, maskCost]

theorem typicalProj_tail {r : ℝ} (hs : ∀ t b, (P t b)ᵀ = P t b)
    (hi : ∀ t b c, P t b * P t c = if b = c then P t b else 0)
    (v : Fin n → H → ℝ) (hv : ∀ t, energy (v t) = 1)
    (hp : ∀ t b, v t ⬝ᵥ (P t b *ᵥ v t) = if b then r else 1-r) :
    energy (pureVec v - typicalProj P S *ᵥ pureVec v) = ∑ b ∈ Sᶜ, maskProb r b := by
  rw [projection_energy _ (typicalProj_symm P S hs) (typicalProj_idem P S hi), energy_pure v hv,
    typicalProj, sum_mulVec, dotProduct_sum]
  simp only [sector, tens_mulVec, pure_dot, hp]
  exact sub_eq_iff_eq_add'.mpr ((maskProb_sum r n).symm.trans
    (Finset.sum_add_sum_compl S (maskProb r)).symm)

end E17.Merge
