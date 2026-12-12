module

public import LeanPlayground.E17.MergeDecoder
public import LeanPlayground.E17.MergeSketch
public import LeanPlayground.E17.MergeRobust

/-!
# Accuracy of a compressed diagonal measurement

For every value of the side information, compose a contractive decoder
with the ideal measurement. The mean squared error is bounded uniformly on
the support of the input diagonal. The continuation estimate then controls
the average score of the resulting protocol.
-/

@[expose] public noncomputable section
namespace E17.Merge

open Matrix E17.Weak
open scoped ComplexOrder

private theorem avg_le {Ω : Type} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ i, f i ≤ g i) :
    avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)

private theorem projection_energy {H : Type} [Fintype H] {P : Matrix H H ℝ}
    (hs : Pᵀ = P) (hi : P * P = P) (v : H → ℝ) :
    energy (P *ᵥ v) ≤ energy v := by
  have hd (x : H → ℝ) : energy x = x ⬝ᵥ x := by simp only [energy, sq, dotProduct]
  have hp : energy (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
    rw [hd, ← Matrix.dotProduct_transpose_mulVec P v (P *ᵥ v), hs, Matrix.mulVec_mulVec, hi]
  have h := energy_nonneg (v - P *ᵥ v)
  rw [hd, sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (P *ᵥ v) v,
    ← hd, ← hd, ← hp] at h
  linarith only [h]

variable {A H K L : Type} [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H]
  [Fintype K] [DecidableEq K] [Nonempty K] [Fintype L]

/-- A single decoder for all unit vectors close to one projected subspace. -/
private theorem decoded {P : Matrix H H ℝ} (hs : Pᵀ = P) (hi : P * P = P)
    {δ : ℝ} (hδ : 0 < δ) (hm : mass P ≤ δ * (Fintype.card K : ℝ))
    {W : Matrix L H ℝ} (hw : Contractive W) :
    ∃ B : Signs K H → Matrix L K ℝ, (∀ z, Contractive (B z)) ∧
      ∀ v, energy v = 1 → energy (v - P *ᵥ v) ≤ δ →
        avg (fun z => energy (B z *ᵥ (sketch z *ᵥ v) - W *ᵥ v)) ≤ 16*δ := by
  choose D hc he using fun z : Signs K H => decoder P hs hi (sketch z)
  refine ⟨fun z => W * D z, fun z v => ?_, fun v hv hp => ?_⟩
  · rw [← Matrix.mulVec_mulVec]
    exact (hw _).trans (hc z v)
  have h := avg_le fun z => (hw _).trans (he z v)
  simp only [Matrix.mulVec_sub W, Matrix.mulVec_mulVec _ W, avg_const_mul, avg_add,
    avg_const, sketch_energy] at h
  refine h.trans ?_
  have hvar := sketch_variance (K := K) P (P *ᵥ v)
  have hdim : 0 < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 2 * mass P / (Fintype.card K : ℝ) ≤ 2*δ := by
    rw [div_le_iff₀ hdim, mul_assoc]
    exact mul_le_mul_of_nonneg_left hm (by norm_num)
  have hv' := (projection_energy hs hi v).trans_eq hv
  have hb := hvar.trans (mul_le_mul hr hv' (energy_nonneg _) (by positivity))
  linarith only [hb, hp]

omit [DecidableEq A] in
private theorem weighted {Ω : Type} [Fintype Ω] {R : Bi A} (hr : R.PosSemidef)
    (htr : R.trace.re = 1) (err : Ω → A × A → ℝ) {e : ℝ}
    (h : ∀ x, (R x x).re ≠ 0 → avg (fun z => err z x) ≤ e) :
    avg (fun z => ∑ x, (R x x).re * err z x) ≤ e := by
  have hn : ∑ x, (R x x).re = 1 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using htr
  rw [avg_sum]
  calc
    _ ≤ ∑ x, (R x x).re * e := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [avg_const_mul]
      by_cases hx : (R x x).re = 0
      · simp [hx]
      exact mul_le_mul_of_nonneg_left (h x hx) (Complex.nonneg_iff.mp hr.diag_nonneg).1
    _ = e := by rw [← Finset.sum_mul, hn, one_mul]

private theorem avg_loss {Ω : Type} [Fintype Ω] [Nonempty Ω] (a b : ℝ) (f : Ω → ℝ) :
    avg (fun z => a - b * f z) = a - b * avg f := by
  rw [← avg_const_mul]
  have hs (g h : Ω → ℝ) : avg (fun z => g z - h z) = avg g - avg h := by
    simp only [avg, Finset.sum_sub_distrib, mul_sub]
  rw [hs (fun _ => a), avg_const]

/-- The expected total score after compression is close to the ideal score.
Only inputs with positive diagonal weight need to be well approximated. -/
theorem accurate {R : Bi A} (hr : R.PosSemidef) (htr : R.trace.re = 1)
    (φ : A → H → ℝ) (hφ : ∀ x, energy (φ x) = 1) (P : A → Matrix H H ℝ)
    (hps : ∀ y, (P y)ᵀ = P y) (hpi : ∀ y, P y * P y = P y)
    {δ : ℝ} (hδ : 0 < δ) (hpm : ∀ y, mass (P y) ≤ δ * (Fintype.card K : ℝ))
    (hpe : ∀ x y, (R (x,y) (x,y)).re ≠ 0 → energy (φ x - P y *ᵥ φ x) ≤ δ)
    (W : A → Matrix L H ℝ) (hw : ∀ y, Contractive (W y)) {l : ℕ} {s : L → ℝ}
    (hs : ∀ j, Score l (filtered R (fun xy => (W xy.2 *ᵥ φ xy.1) j)) (s j))
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ (B : Signs K H → A → Matrix L K ℝ) (t : Signs K H → L → ℝ),
      (∀ z y, Contractive (B z y)) ∧
      (∀ z j, Score l (filtered R (fun xy => (B z xy.2 *ᵥ (sketch z *ᵥ φ xy.1)) j)) (t z j)) ∧
      (1-η)*(∑ j, s j) - (2:ℝ)^l/η*(16*δ) ≤ avg (fun z => ∑ j, t z j) := by
  choose D hc he using fun y => decoded (hps y) (hpi y) hδ (hpm y) (hw y)
  let U (z : Signs K H) (j : L) (xy : A × A) := (D xy.2 z *ᵥ (sketch z *ᵥ φ xy.1)) j
  let V (j : L) (xy : A × A) := (W xy.2 *ᵥ φ xy.1) j
  choose t ht hb using fun z => robust hr (U z) V hs hη hη'
  refine ⟨fun z y => D y z, t, fun z y => hc y z, ht, ?_⟩
  have bound := avg_le hb
  rw [avg_loss] at bound
  apply le_trans _ bound
  apply sub_le_sub_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply weighted hr htr
  rintro ⟨x,y⟩ hxy
  exact he y (φ x) (hφ x) (hpe x y hxy)

end E17.Merge
