module

public import LeanPlayground.E17.BellBank

/-!
# Exact finite-block score for a binary alphabet

Surplus singlets can be discarded. If more output pairs are requested
than are available, the parties append the same fixed local basis state,
which preserves the unnormalised overlap.
-/

@[expose] public noncomputable section
namespace E17.Box
open Matrix
open scoped ComplexOrder

private theorem pad {H : Type} [Fintype H] [DecidableEq H] {j : ℕ}
    (R : Bi H) (hc : Fintype.card H = 2^j) (l : ℕ) :
    Score (l+j) R (overlap R) := by
  let z := Classical.arbitrary (Out l)
  let A : Matrix (Out l) Unit ℂ := Matrix.of fun i _ => if i = z then 1 else 0
  have ha : Aᴴ * A = 1 := by
    ext ⟨⟩ ⟨⟩
    simp [A, Matrix.mul_apply, apply_ite (star : ℂ → ℂ)]
  have hm : (Matrix.kronecker A (1 : Matrix H H ℂ))ᴴ *
      Matrix.kronecker A (1 : Matrix H H ℂ) = 1 := by
    simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ha, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]
  have ho : overlap (act A A trivialPair) = 1 := by
    simp [A, act, trivialPair, Matrix.kronecker, overlap, Matrix.mul_apply,
      mul_ite, apply_ite (star : ℂ → ℂ)]
  have hh : (act A A trivialPair).IsHermitian :=
    (Matrix.PosSemidef.one.mul_mul_conjTranspose_same (Matrix.kronecker A A)).isHermitian
  apply (Weak.score_unit R).mp
  apply Score.localMap hm hm
  rw [act_par, show act 1 1 R = R by simp [act, Matrix.kronecker]]
  have he : overlap (par (act A A trivialPair) R) = overlap R := by
    rw [overlap_par hh, ho, one_mul]
  rw [← he]
  exact Score.done _ (by simp [Out, hc, pow_add])

/-- The exact score is attained for both target-size regimes. -/
theorem binary_score (j k : ℕ) : Score k (copies 2 j) ((2:ℝ)^(min j k)) := by
  rcases le_total k j with h|h
  · rw [min_eq_right h]
    exact Weak.bank_score h
  rw [min_eq_left h]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨A, B, ha, hb, he⟩ := bell_witness j
  rw [← he, Nat.add_comm]
  exact Score.localMap ha hb (pad _ (word_card 2 j) l)

/-- The Bell test bounds the score by the output size, while the
partial transpose bound controls it by the number of input singlets. -/
theorem binary_upper (j k : ℕ) {s : ℝ} (h : Score k (copies 2 j) s) :
    s ≤ (2:ℝ)^(min j k) := by
  rcases le_total k j with hk|hk
  · rw [min_eq_right hk]
    have hv := copies_state (d := 2) (by decide) j
    obtain ⟨S, hS, hs⟩ := h.run (Out k) (Fintype.card_fin _) hv.1
    simpa only [hS.trace_eq, hv.2, Complex.one_re, Out, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, mul_one] using hs.trans (overlap_bounds (hS.psd hv.1)).2
  rw [min_eq_left hk]
  obtain ⟨P, N, hp, hn, he, ht⟩ := copies_cost (d := 2) (by decide) j
  norm_num at ht
  exact (h.bound hp hn he).trans_eq ht

end E17.Box
