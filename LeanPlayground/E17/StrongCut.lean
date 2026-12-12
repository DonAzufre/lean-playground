module

public import LeanPlayground.E17.EighthCut
public import LeanPlayground.E17.MomentRate

/-!
# A finite-block fourth-moment converse

Choose the absolute cost of the resolvent cutoff independently of the
output dimension. The fourth-moment estimate then bounds the two charges
at every leaf and gives an exponential estimate for the Bell fidelity.
-/

@[expose] public noncomputable section
namespace E17

open Matrix
open scoped ComplexOrder

variable {H J : Type} [Fintype H] [Fintype J] [DecidableEq J]

/-- An absolute cutoff budget trades one power of the cost against the
eighth power of the pairing. -/
private theorem strong_cut_full (A : Matrix J H ℂ) {L : ℝ} (hL : 0 < L) :
    ∃ Q : Matrix J J ℂ, Q.IsHermitian ∧ hs2 (Q*A) ≤ hs2 A ∧ hs2 (1 - Q) ≤ L ∧
      ∀ (B : Matrix J H ℂ) (M : Matrix H H ℂ),
        L * ((cut A Q B)ᴴ * M).trace.re ^ 8 ≤ (hs2 A * hs2 B) ^ 4 * eighth M := by
  rcases (hs2_nonneg A).eq_or_lt with hz | ha
  · have h0 : A = 0 :=
      Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext hz.symm
        (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg).2.symm)
    refine ⟨1, isHermitian_one, by simp, ?_, ?_⟩
    · simpa [hs2] using hL.le
    · simp [h0, cut, hs2]
  let t := L / hs2 A
  have ht : 0 < t := div_pos hL ha
  have he : t * hs2 A = L := div_mul_cancel₀ _ ha.ne'
  obtain ⟨Q, hQ, hcost, hnorm, hgram⟩ := resolvent_bounds A ht
  refine ⟨Q, hQ, hnorm, hcost.trans_eq he, fun B M => ?_⟩
  have hM : 0 ≤ eighth M := hs2_nonneg _
  have h₄ : t * fourth (Q * A) ≤ hs2 A := by
    rw [← one_smul ℝ (1 : Matrix J J ℂ)] at hgram
    simpa only [one_mul] using (fourth_le_of_gram _ _ _ hgram).trans
      (mul_le_mul_of_nonneg_left hnorm zero_le_one)
  have hcs := pow_le_pow_left₀ (sq_nonneg _) (cut_sq A B Q M hQ) 4
  rw [← pow_mul, mul_pow] at hcs
  apply (mul_le_mul_of_nonneg_left hcs hL.le).trans
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (compressed_fourth (Q * A) M)
    (pow_nonneg (hs2_nonneg B) 4)) hL.le).trans
  rw [← he]
  calc
    _ = hs2 A * hs2 B ^ 4 * eighth M * (hs2 (Q * A) ^ 2 * (t * fourth (Q * A))) := by ring
    _ ≤ hs2 A * hs2 B ^ 4 * eighth M * (hs2 A ^ 2 * hs2 A) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (hs2_nonneg _) hnorm 2)
        h₄ (mul_nonneg ht.le (hs2_nonneg _)) (sq_nonneg _)) (by positivity)
    _ = _ := by ring

/-- An absolute cutoff budget trades one power of the cost against the
eighth power of the pairing. -/
theorem strong_cut (A : Matrix J H ℂ) {L : ℝ} (hL : 0 < L) :
    ∃ Q : Matrix J J ℂ, hs2 (1 - Q) ≤ L ∧
      ∀ (B : Matrix J H ℂ) (M : Matrix H H ℂ),
        L * ((cut A Q B)ᴴ * M).trace.re ^ 8 ≤ (hs2 A * hs2 B) ^ 4 * eighth M := by
  obtain ⟨Q, _, _, hcost, hcut⟩ := strong_cut_full A hL
  exact ⟨Q, hcost, hcut⟩

private theorem strong_form {n : ℕ} {Z : Matrix (word 3 n) (word 3 n) ℂ} {L u b : ℝ}
    (hL : 0 < L) (he : L ^ 5 * (8 : ℝ) ^ n = b * ((3 : ℝ) ^ n) ^ 4) (hu : 0 ≤ u)
    (hpur : L / ((3 : ℝ) ^ n) ^ 2 * u < form (copies 3 n) Z →
      (8 : ℝ) ^ n * eighth (applyOp (copies 3 n) Z) ≤ b * hs2 (applyOp (copies 3 n) Z) ^ 4)
    (hcut : ∀ M : Matrix (word 3 n) (word 3 n) ℂ,
      L * (Zᴴ * M).trace.re ^ 8 ≤ u ^ 4 * eighth M) :
    form (copies 3 n) Z ≤ L / ((3 : ℝ) ^ n) ^ 2 * u := by
  let r := (3 : ℝ) ^ n
  let M := applyOp (copies 3 n) Z
  let f := form (copies 3 n) Z
  have hr : 0 < r := by unfold r; positivity
  have hf : r * hs2 M = f := hs2_apply_copies n Z
  have hx : L * f ^ 8 ≤ u ^ 4 * eighth M := hcut M
  change L ^ 5 * (8 : ℝ) ^ n = b * r ^ 4 at he
  change f ≤ L / r ^ 2 * u
  rcases le_or_gt f (L / r ^ 2 * u) with h | h
  · exact h
  have hp : 0 < f := lt_of_le_of_lt (by positivity) h
  apply le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (8 : ℝ) ^ n * r ^ 4 * L * f ^ 4)
  calc
    _ = ((8 : ℝ) ^ n * r ^ 4) * (L * f ^ 8) := by ring
    _ ≤ ((8 : ℝ) ^ n * r ^ 4) * (u ^ 4 * eighth M) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = (u ^ 4 * r ^ 4) * ((8 : ℝ) ^ n * eighth M) := by ring
    _ ≤ (u ^ 4 * r ^ 4) * (b * hs2 M ^ 4) :=
      mul_le_mul_of_nonneg_left (hpur h) (by positivity)
    _ = b * u ^ 4 * f ^ 4 := by rw [← hf]; ring
    _ = _ := by
      field_simp
      linear_combination -(u ^ 4) * he

/-- Only branches above the target cutoff need a purity bound. The factor
b allows stronger bounds on the particular support vectors they select. -/
theorem strong_budget_of_large {n k : ℕ} {s L b : ℝ}
    (hL : 0 < L) (he : L ^ 5 * (8 : ℝ) ^ n = b * ((3 : ℝ) ^ n) ^ 4)
    (hpur : ∀ {O : Type} [Fintype O] [DecidableEq O]
      (A B : Matrix O (word 3 n) ℂ) (Q : Matrix O O ℂ), Q.IsHermitian →
      hs2 (Q*A) ≤ hs2 A →
      L / ((3 : ℝ) ^ n) ^ 2 * (hs2 A * hs2 B) < form (copies 3 n) (cut A Q B) →
      (8 : ℝ) ^ n * eighth (applyOp (copies 3 n) (cut A Q B)) ≤
        b * hs2 (applyOp (copies 3 n) (cut A Q B)) ^ 4)
    (hs : TwoTraces (copies 3 n) k s) : s ≤ 4 * L := by
  let r := (3 : ℝ) ^ n
  have hr : 0 < r := by unfold r; positivity
  have hρ := copies_state (d := 3) (by decide) n
  have hb : s ≤ 2 * L * (copies 3 n).trace.re +
      (2 * (L / r ^ 2)) * (1 : Bi (word 3 n)).trace.re := by
    apply hs _ _ (by positivity) (by positivity)
    intro O fin dec A B _
    obtain ⟨Q, hh, hnorm, hQ, hB⟩ := strong_cut_full A hL
    have hx := strong_form (Z := cut A Q B) hL he
      (mul_nonneg (hs2_nonneg A) (hs2_nonneg B)) (hpur A B Q hh hnorm) (hB B)
    have ht : (act A B (copies 3 n)).PosSemidef :=
      hρ.1.mul_mul_conjTranspose_same (Matrix.kronecker A B)
    refine (overlap_cut ht Q).trans ?_
    rw [form_act, trace_act_one]
    have h0 := (Complex.nonneg_iff.mp ht.trace_nonneg).1
    dsimp only [r]
    linarith only [hx, mul_le_mul_of_nonneg_right hQ h0]
  rw [hρ.2, Complex.one_re, trace_identity_word] at hb
  change s ≤ 2 * L * 1 + 2 * (L / r ^ 2) * r ^ 2 at hb
  exact hb.trans_eq (by field_simp; ring)

/-- An output-dimension independent upper bound on the unnormalised
Bell overlap for every protocol satisfying the two-trace inequality. -/
theorem strong_budget {n k : ℕ} {s : ℝ}
    (hpur : ∀ M, supported (copies 3 n) M → (8 : ℝ) ^ n * eighth M ≤ hs2 M ^ 4)
    (hs : TwoTraces (copies 3 n) k s) :
    s ≤ 4 * Real.exp ((n : ℝ) * Real.log (81 / 8) / 5) := by
  let L := Real.exp ((n : ℝ) * Real.log (81 / 8) / 5)
  let r := (3 : ℝ) ^ n
  have hL : 0 < L := Real.exp_pos _
  have he : L ^ 5 * (8 : ℝ) ^ n = r ^ 4 := by
    unfold L r
    rw [← Real.exp_nat_mul, Nat.cast_ofNat,
      show (5 : ℝ) * (n * Real.log (81 / 8) / 5) = n * Real.log (81 / 8) by ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num), ← mul_pow, ← pow_mul, mul_comm n 4, pow_mul]
    norm_num
  refine strong_budget_of_large hL (b := 1) (by rw [one_mul]; exact he) ?_ hs
  intro O fin dec A B Q _ _ _
  rw [one_mul]
  exact hpur _ ⟨cut A Q B, rfl⟩

/-- Dividing the overlap by the output dimension gives exponential
decay above the fourth-moment threshold. -/
theorem strong_fidelity {n k : ℕ} {s : ℝ}
    (hpur : ∀ M, supported (copies 3 n) M → (8 : ℝ) ^ n * eighth M ≤ hs2 M ^ 4)
    (hs : TwoTraces (copies 3 n) k s) :
    s / (2 : ℝ) ^ k ≤ 4 * Real.exp ((n : ℝ) * Real.log (81 / 8) / 5 - k * Real.log 2) := by
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (strong_budget hpur hs) (by positivity)

end E17
