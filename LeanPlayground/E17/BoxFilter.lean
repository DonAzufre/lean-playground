module

public import LeanPlayground.E17.MergeEffect
public import LeanPlayground.E17.Forms
public import LeanPlayground.E17.BoxTwirl

/-!
# Bounding a single local filter by the complete-protocol score

Alice turns the filter into a complete instrument by applying all the
symmetries and normalizing. Bob applies the same symmetry before his
instrument, so every copy of the original subtree sees the same input
up to a scalar.
-/

@[expose] public noncomputable section
namespace E17.Box
open Matrix
open scoped ComplexOrder

variable {H J L : Type} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J] [Fintype L]

private theorem score_round {k : ℕ} {R : Bi H} {I : Type} [Fintype I]
    (V : I → Matrix H H ℂ) (hv : ∀ i, (V i)ᴴ * V i = 1)
    (hinv : ∀ i, act (V i) (V i) R = R)
    (A : Matrix J H ℂ) {c : ℝ} (hc : 0 < c)
    (ht : (∑ i, (V i)ᴴ * (Aᴴ * A) * V i) = c • 1)
    (B : L → Matrix J H ℂ) (hb : Complete B)
    (s : L → ℝ) (hs : ∀ l, Score k (act A (B l) R) (s l)) :
    Score k R ((Fintype.card I : ℝ) * (c⁻¹ * ∑ l, s l)) := by
  let r := Real.sqrt (c⁻¹)
  have hr : r*r = c⁻¹ := Real.mul_self_sqrt (by positivity)
  have hmul (X : Matrix J H ℂ) (i : I) :
      (X * V i)ᴴ * (X * V i) = (V i)ᴴ * (Xᴴ * X) * V i := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have ha : Complete (fun i => r • (A * V i)) := by
    simp only [Complete, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hr, hmul, ← Finset.smul_sum, ht, inv_mul_cancel₀ hc.ne',
      one_smul]
  have hb' (i : I) : Complete (fun l => B l * V i) := by
    unfold Complete at hb ⊢
    simp only [hmul, ← Matrix.sum_mul, ← Matrix.mul_sum, hb, Matrix.mul_one, hv]
  have e : (Fintype.card I : ℝ) * (c⁻¹ * ∑ l, s l) = ∑ _ : I, ∑ l, c⁻¹ * s l := by
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [e]
  apply Score.round (s := fun _ l => c⁻¹ * s l) (B := fun i l => B l * V i) ha hb'
  intro i l
  have eq : act (r • (A * V i)) (B l * V i) R = c⁻¹ • act A (B l) R := by
    have hact : act (A * V i) (B l * V i) R = act A (B l) R := by rw [← act_act, hinv]
    simp only [act, Matrix.kronecker, Matrix.smul_kronecker, Matrix.conjTranspose_smul,
      star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr]
    exact congrArg (fun T : Bi J => c⁻¹ • T) hact
  rw [eq]
  exact (hs l).scale _

/-- A fixed first filter and its entire continuation inherit the bound
for a complete protocol, multiplied by the probability of that filter. -/
theorem filter_bound {d n k : ℕ} (hd : 2 ≤ d)
    {U : ℝ} (hu : ∀ s : ℝ, Score k (copies d n) s → s ≤ U)
    {J L : Type} [Fintype J] [DecidableEq J] [Fintype L]
    (A : Matrix J (word d n) ℂ) (B : L → Matrix J (word d n) ℂ)
    (hb : Complete B) (s : L → ℝ)
    (hs : ∀ l, Score k (act A (B l) (copies d n)) (s l)) :
    ∑ l, s l ≤ U * hs2 A / (d:ℝ)^n := by
  have him := (Complex.nonneg_iff.mp
    (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).2
  have he : (Aᴴ * A).trace = (hs2 A : ℂ) := Complex.ext rfl him.symm
  rcases (hs2_nonneg A).eq_or_lt with hz | ha
  · have h0 : A = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
      (by rw [he, ← hz, Complex.ofReal_zero])
    have hs0 (l : L) : s l = 0 := by
      obtain ⟨E, _, _, eq, _⟩ := Merge.effect (hs l)
      simpa [h0, act, Matrix.kronecker] using eq
    simp [hs0, ← hz]
  obtain ⟨I, instI, neI, V, hv, hinv, ht⟩ := twirl d n hd
  let c := (Fintype.card I : ℝ) * hs2 A / (d:ℝ)^n
  have hd0 : 0 < d := by omega
  have hI : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr neI)
  have hc : 0 < c := by unfold c; positivity
  have ht' : (∑ i, (V i)ᴴ * (Aᴴ * A) * V i) = c • 1 := by
    rw [ht, he, ← Complex.coe_smul]
    unfold c
    push_cast
    rfl
  have h := hu _ (score_round V hv hinv A hc ht' B hb s hs)
  have heq : (Fintype.card I : ℝ) * (c⁻¹ * ∑ l, s l) =
      (∑ l, s l) * (d:ℝ)^n / hs2 A := by
    unfold c
    field_simp
  rwa [heq, div_le_iff₀ ha, ← le_div_iff₀ (by positivity : 0 < (d:ℝ)^n)] at h

end E17.Box
