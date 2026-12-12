module

public import LeanPlayground.E17.Protocol
public import LeanPlayground.E17.Cost
public import LeanPlayground.E17.Registers
public import LeanPlayground.E17.Bell

/-! Positive states, a multi-copy converse and the Bell-pair base case. -/

@[expose] public noncomputable section
namespace E17
open scoped ComplexOrder

variable {d : ℕ}

theorem copies_state (hd : 2 ≤ d) (n : ℕ) :
    (copies d n).PosSemidef ∧ (copies d n).trace = 1 := by
  induction n with
  | zero =>
    change trivialPair.PosSemidef ∧ trivialPair.trace = 1
    exact ⟨Matrix.PosSemidef.one, by simp [trivialPair]⟩
  | succ n ih =>
    change (par (rho d) (copies d n)).PosSemidef ∧ (par (rho d) (copies d n)).trace = 1
    exact ⟨par_psd (rho_psd hd) ih.1, by rw [trace_par, trace_rho hd, ih.2, mul_one]⟩

theorem copies_cost (hd : 2 ≤ d) (n : ℕ) :
    ∃ P N : Bi (word d n), P.PosSemidef ∧ N.PosSemidef ∧ pt (copies d n) = P - N ∧
      P.trace.re + N.trace.re = (1 + 2 / (d : ℝ)) ^ n := by
  induction n with
  | zero =>
    refine ⟨trivialPair, 0, Matrix.PosSemidef.one, Matrix.PosSemidef.zero, ?_, ?_⟩
    · change pt trivialPair = trivialPair - 0
      ext ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
      simp [pt, trivialPair]
    · change trivialPair.trace.re + (0 : Bi Unit).trace.re = _
      simp [trivialPair]
  | succ n ih =>
    rw [pow_succ']
    exact par_cost (rho_cost hd) ih

/-- A block protocol with squared Bell fidelity at least 1 - ε.
The score counts the overlap on the whole input, including failed outcomes. -/
def block (d n k : ℕ) (ε : ℝ) : Prop :=
  ∃ s : ℝ, Score k (copies d n) s ∧ (2 : ℝ) ^ k * (1 - ε) ≤ s

theorem block_converse (hd : 2 ≤ d) (n k : ℕ) (ε : ℝ) (h : block d n k ε) :
    (2 : ℝ)^k * (1-ε) ≤ (1 + 2 / (d : ℝ))^n := by
  obtain ⟨s, hs, hle⟩ := h
  obtain ⟨P, N, hp, hn, he, ht⟩ := copies_cost hd n
  exact hle.trans ((hs.bound hp hn he).trans_eq ht)

theorem bell_score (n : ℕ) : Score n (copies 2 n) ((2 : ℝ)^n) := by
  obtain ⟨A, B, ha, hb, he⟩ := bell_witness n
  rw [← he]
  exact Score.localMap ha hb (.done _ (word_card 2 n))

end E17
