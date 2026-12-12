module

public import LeanPlayground.E17.MergeSketch
public import LeanPlayground.E17.MergeFilter
public import LeanPlayground.E17.Operational
import LeanPlayground.E17.WeakMeasure
import LeanPlayground.E17.BellBank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An LOCC realization of the sign sketch

Alice's instrument uses the public sign table as outcome. Bob can choose his
contraction coherently from his input and the table. We add rows factoring
the positive defect of that contraction. The extra outcomes have zero score.
-/

@[expose] public noncomputable section

namespace E17.Merge
open Matrix E17.Weak
open scoped ComplexOrder

variable {A H K L : Type} [Fintype K] [DecidableEq K]

/-- Eliminate column k by one congruence, also allowing a zero pivot. -/
private theorem pivot (M : Matrix K K ℝ) (h : M.PosSemidef) (k : K) :
    ∃ z : K → ℝ, ∃ N : Matrix K K ℝ, N.PosSemidef ∧
      (∀ i, N i k = 0) ∧ (∀ j, (∀ i, M i j = 0) → ∀ i, N i j = 0) ∧
      ∀ i j, z i * z j + N i j = M i j := by
  let w := fun i => M i k / M k k
  let C := 1 - vecMulVec w (Pi.single k (1 : ℝ))
  let N := C * M
  have entry (i j : K) : N i j = M i j - w i * M k j := by
    unfold N
    simp only [C, Matrix.sub_mul, Matrix.one_mul, vecMulVec_mul, single_one_vecMul]
    rfl
  have kill : N.col k = 0 := by
    funext i
    change N i k = 0
    rw [entry]
    by_cases hd : M k k = 0
    · have hz : M *ᵥ Pi.single k 1 = 0 :=
        h.dotProduct_mulVec_zero_iff.mp (by simp [hd])
      rw [mulVec_single_one] at hz
      have hi : M i k = 0 := congrFun hz i
      simp [hi, hd]
    unfold w
    rw [div_mul_cancel₀ _ hd, sub_self]
  refine ⟨fun i => M i k / Real.sqrt (M k k), N, ?_, fun i => congrFun kill i, ?_, ?_⟩
  · have eq : N * Cᴴ = N := by
      rw [conjTranspose_eq_transpose_of_trivial]
      simp only [C, transpose_sub, transpose_one, transpose_vecMulVec, Matrix.mul_sub,
        Matrix.mul_one, mul_vecMulVec, mulVec_single_one, kill, zero_vecMulVec, sub_zero]
    exact eq ▸ (show (N * Cᴴ).PosSemidef from h.mul_mul_conjTranspose_same C)
  · intro j hj i
    simp [entry, hj]
  · intro i j
    have hs : M j k = M k j := by simpa using h.isHermitian.apply k j
    rw [entry, div_mul_div_comm, Real.mul_self_sqrt h.diag_nonneg, hs]
    unfold w
    ring

private theorem gram_rows (s : Finset K) (M : Matrix K K ℝ) (h : M.PosSemidef)
    (hs : ∀ j ∉ s, ∀ i, M i j = 0) :
    ∃ F : K → K → ℝ, ∀ i j, ∑ k ∈ s, F k i * F k j = M i j := by
  induction s using Finset.induction_on generalizing M with
  | empty =>
    exact ⟨0, fun i j => by simp [hs j (by simp) i]⟩
  | @insert k s hks ih =>
    obtain ⟨z,N,hn,hk,hz,e⟩ := pivot M h k
    have hn' (j : K) (hj : j ∉ s) : ∀ i, N i j = 0 := by
      by_cases he : j = k
      · subst j; exact hk
      exact hz j (hs j (by simp [he, hj]))
    obtain ⟨F,hf⟩ := ih N hn hn'
    refine ⟨fun a => if a = k then z else F a, fun i j => ?_⟩
    simp only [Finset.sum_insert hks, ite_true]
    rw [← e, ← hf]
    exact congrArg (z i * z j + ·) <| Finset.sum_congr rfl fun a ha => by
      rw [ite_eq_right (show a ≠ k by rintro rfl; exact hks ha)]

variable [Fintype A] [DecidableEq A] [Fintype H] [DecidableEq H] [Fintype L]

/-- Add rows indexed by the input space to form an isometry. -/
private theorem extra_rows (B : Matrix L K ℝ) (h : Contractive B) :
    ∃ F : K → K → ℝ, ∀ i j, (∑ a, B a i * B a j) + (∑ k, F k i * F k j) =
      if i = j then 1 else 0 := by
  have hd : (1 - Bᵀ * B).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [← conjTranspose_eq_transpose_of_trivial]
      exact isHermitian_one.sub (isHermitian_conjTranspose_mul_self B)
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec,
      dotProduct_transpose_mulVec]
    exact sub_nonneg.mpr (by simpa only [energy, sq, dotProduct] using h x)
  obtain ⟨F,hF⟩ := gram_rows Finset.univ _ hd (by simp)
  refine ⟨F, fun i j => ?_⟩
  rw [hF, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply]
  simp only [transpose_apply, add_sub_cancel]


private def raw (s : Signs K H) (k : K) (v : H → ℝ) :=
  ∑ i, sgn (s (k,i)) * v i

private theorem raw_covariance (k u : K) (v : H → ℝ) :
    avg (fun s : Signs K H => raw s k v * raw s u v) = if k = u then energy v else 0 := by
  have e (s : Signs K H) : raw s k v * raw s u v =
      ∑ i, ∑ j, (sgn (s (k,i)) * sgn (s (u,j))) * (v i * v j) := by
    rw [raw, raw, Finset.sum_mul]
    simp only [Finset.mul_sum, mul_mul_mul_comm]
  simp only [e, avg_sum, avg_mul_const, avg_sgn_mul, Prod.mk.injEq]
  by_cases h : k = u <;> simp [h, ite_mul, energy, sq]

private def encode (φ : A → H → ℝ) (s : Signs K H) (k : K) (x : A) :=
  raw s k (φ x) / Real.sqrt (Fintype.card (Signs K H) : ℝ)

private theorem encode_complete (φ : A → H → ℝ) (hφ : ∀ x, energy (φ x) = 1) :
    Complete (fun s : Signs K H => compress (encode φ s)) := by
  apply complete_compress (encode φ)
  intro k u x
  simp only [encode, div_mul_div_comm, Real.mul_self_sqrt (by positivity :
    (0:ℝ) ≤ Fintype.card (Signs K H))]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [mul_comm, ← avg, raw_covariance, hφ]

variable [Nonempty K]

omit [DecidableEq K] [DecidableEq H] in
private theorem raw_eq (s : Signs K H) (k : K) (v : H → ℝ) :
    raw s k v = Real.sqrt (Fintype.card K : ℝ) * (sketch s *ᵥ v) k := by
  have hp : Real.sqrt (Fintype.card K : ℝ) ≠ 0 := by positivity
  simp only [raw, Matrix.mulVec, dotProduct, sketch, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by field_simp

omit [Fintype A] [DecidableEq A] [Fintype L] in
private theorem contract (φ : A → H → ℝ) (s : Signs K H) (B : A → Matrix L K ℝ)
    (j : L) (x y : A) :
    ∑ k, encode φ s k x * B y j k =
      (Real.sqrt (Fintype.card K : ℝ) / Real.sqrt (Fintype.card (Signs K H) : ℝ)) *
        (B y *ᵥ (sketch s *ᵥ φ x)) j := by
  unfold encode
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [raw_eq]
  ring

omit [Fintype L] in
private theorem act_encode (R : Bi A) (φ : A → H → ℝ) (s : Signs K H)
    (B : A → Matrix L K ℝ) (j : L) :
    act (compress (encode φ s)) (compress (fun k y => B y j k)) (par (bellProj K) R) =
      (Fintype.card (Signs K H) : ℝ)⁻¹ •
        filtered R (fun xy => (B xy.2 *ᵥ (sketch s *ᵥ φ xy.1)) j) := by
  ext x y
  rw [act_compress, contract, contract]
  simp only [Matrix.smul_apply, Complex.real_smul, filtered, Matrix.of_apply,
    ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  have hp : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [mul_assoc, mul_mul_mul_comm, mul_assoc _ (_ / _) (_ / _), ← sq, div_pow,
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  simp only [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hp, one_mul]

private theorem physical_bell {l : ℕ} (R : Bi A)
    (φ : A → H → ℝ) (hφ : ∀ x, energy (φ x) = 1)
    (B : Signs K H → A → Matrix L K ℝ) (hB : ∀ s y, Contractive (B s y))
    (t : Signs K H → L → ℝ)
    (ht : ∀ s j, Score l (filtered R (fun xy =>
      (B s xy.2 *ᵥ (sketch s *ᵥ φ xy.1)) j)) (t s j)) :
    Score l (par (bellProj K) R) (avg (fun s => ∑ j, t s j)) := by
  choose F hF using fun s y => extra_rows (B s y) (hB s y)
  let g (s : Signs K H) : L ⊕ K → K → A → ℝ :=
    Sum.elim (fun j k y => B s y j k) (fun a k y => F s y a k)
  have hg (s : Signs K H) : Complete (fun j => compress (g s j)) := by
    apply complete_compress (g s)
    intro i j y
    rw [Fintype.sum_sum_type]
    exact hF s y i j
  let f (s : Signs K H) : L ⊕ K → ℝ :=
    Sum.elim (fun j => (Fintype.card (Signs K H) : ℝ)⁻¹ * t s j) (fun _ => 0)
  have e : avg (fun s => ∑ j, t s j) = ∑ s, ∑ j, f s j := by
    simp only [f, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero,
      add_zero, avg, ← Finset.mul_sum]
  rw [e]
  apply Score.round (A := fun s => compress (encode φ s))
    (B := fun s j => compress (g s j)) (s := f) (encode_complete φ hφ) hg
  intro s j
  cases j with
  | inl j =>
    simp only [g, f, Sum.elim_inl, act_encode]
    exact (ht s j).scale _
  | inr k => exact .giveUp _

/-- One round consumes m Bell pairs. The sign average of all successful
continuation scores is achieved by a complete protocol. -/
theorem physical [DecidableEq L] {m l : ℕ} (R : Bi A)
    (φ : A → H → ℝ) (hφ : ∀ x, energy (φ x) = 1)
    (B : Signs (Out m) H → A → Matrix L (Out m) ℝ) (hB : ∀ s y, Contractive (B s y))
    (t : Signs (Out m) H → L → ℝ)
    (ht : ∀ s j, Score l (filtered R (fun xy =>
      (B s xy.2 *ᵥ (sketch s *ᵥ φ xy.1)) j)) (t s j)) :
    Score l (par (copies 2 m) R) (avg (fun s => ∑ j, t s j)) :=
  bank_convert_card (Out m) (Fintype.card_fin _) (physical_bell R φ hφ B hB t ht)

end E17.Merge
