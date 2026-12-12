module

import LeanPlayground

/-! # Check the conclusions against Mathlib's cycle graph without local model definitions -/

open SimpleGraph

/- Full A36 statements using only Mathlib's graph, matrix exponential and real time. -/
example {n : ℕ} (hn : 5 ≤ n) (t : ℝ) (j : Fin n) :
    ∃ i : Fin n, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • (cycleGraph n).adjMatrix ℂ) i j‖ ^ 2
      ≠ 1 / (n : ℝ) :=
  A36.cycleGraph_noMixing_all hn t j

example {n : ℕ} (hn : 5 ≤ n) :
    ¬ ∃ t : ℝ, ∀ i j : Fin n,
      ‖NormedSpace.exp ((Complex.I * (t : ℂ)) • (cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 =
        1 / (n : ℝ) := by
  rintro ⟨t,ht⟩
  rw [mul_comm Complex.I] at ht
  exact (show ¬ (n = 3 ∨ n = 4) by omega)
    ((A36.cycleGraph_mixing_iff (by omega : 3 ≤ n)).mp ⟨t,ht⟩)

example {n : ℕ} (hn : 3 ≤ n) :
    (∃ t : ℝ, 0 < t ∧ ∀ i j : Fin n,
      ‖NormedSpace.exp (((t : ℂ) * Complex.I) • (cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 =
        1 / (n : ℝ)) ↔ n = 3 ∨ n = 4 :=
  A36.cycleGraph_mixing_iff_pos hn

example {n : ℕ} (hn : 5 ≤ n) (hp : IsPrimePow n) (t : ℝ) (j : Fin n) :
    ∃ i : Fin n, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • (cycleGraph n).adjMatrix ℂ) i j‖ ^ 2
      ≠ 1 / (n : ℝ) :=
  A36.cycleGraph_noMixing hn (Or.inr (Or.inl hp)) t j

example (t : ℝ) (j : Fin 21) :
    ∃ i : Fin 21, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • (cycleGraph 21).adjMatrix ℂ) i j‖ ^ 2
      ≠ 1 / (21 : ℝ) := by
  simpa only [Nat.cast_ofNat] using A36.noMixing21.cycleGraph (by decide) t j

example (t : ℝ) (j : Fin 25) :
    ∃ i : Fin 25, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • (cycleGraph 25).adjMatrix ℂ) i j‖ ^ 2
      ≠ 1 / (25 : ℝ) := by
  simpa only [Nat.cast_ofNat] using A36.noMixing25.cycleGraph (by decide) t j

example (t : ℝ) (j : Fin 27) :
    ∃ i : Fin 27, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • (cycleGraph 27).adjMatrix ℂ) i j‖ ^ 2
      ≠ 1 / (27 : ℝ) := by
  have h : A36.NoMixing 27 := A36.noMixing_primePow (by decide +kernel) (by decide)
  simpa only [Nat.cast_ofNat] using h.cycleGraph (by decide) t j

example {m : ℕ} (hp : IsPrimePow m) (t : ℝ) (j : Fin (3 * m)) :
    ∃ i : Fin (3 * m), ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (cycleGraph (3 * m)).adjMatrix ℂ) i j‖ ^ 2
      ≠ 1 / ((3 * m : ℕ) : ℝ) := by
  have hm : 1 < m := hp.one_lt
  exact A36.cycleGraph_noMixing (by omega) (.inr (.inr (.inl ⟨m, hp, rfl⟩))) t j

example (k : ℕ) (t : ℝ) (j : Fin (5 * 3 ^ k)) :
    ∃ i : Fin (5 * 3 ^ k), ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (cycleGraph (5 * 3 ^ k)).adjMatrix ℂ) i j‖ ^ 2
      ≠ 1 / ((5 * 3 ^ k : ℕ) : ℝ) := by
  have : 0 < 3 ^ k := by positivity
  exact (A36.noMixing_five_mul_three_pow k).cycleGraph (by omega) t j

example (t : ℝ) (j : Fin 35) :
    ∃ i : Fin 35, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • (cycleGraph 35).adjMatrix ℂ) i j‖ ^ 2
      ≠ 1 / (35 : ℝ) := by
  simpa only [Nat.cast_ofNat] using A36.noMixing35.cycleGraph (by decide) t j

example {n : ℕ} (lo : 5 ≤ n) (hi : n < 77) (t : ℝ) (j : Fin n) :
    ∃ i : Fin n, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • (cycleGraph n).adjMatrix ℂ) i j‖ ^ 2
      ≠ 1 / (n : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  exact (A36.noMixing_of_lt_77 lo hi).cycleGraph (by omega) t j

example {n : ℕ} (hn : 3 ≤ n) {t : ℝ} (ht : IsAlgebraic ℚ t) (ht0 : t ≠ 0)
    (i j : Fin n) : Transcendental ℚ
      (‖NormedSpace.exp (((t : ℂ) * Complex.I) • (cycleGraph n).adjMatrix ℂ) i j‖ ^ 2) :=
  A36.cycleGraph_transcendental_probability hn ht ht0 i j

example {n : ℕ} (lo : 3 ≤ n) (hi : n < 77) :
    (∃ t : ℝ, ∀ i j : Fin n, ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 = 1 / (n : ℝ)) ↔
        n = 3 ∨ n = 4 :=
  A36.cycleGraph_mixing_iff_of_lt_77 lo hi

example (t : ℝ) (j : Fin 55) :
    ∃ i : Fin 55, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • (cycleGraph 55).adjMatrix ℂ) i j‖ ^ 2
      ≠ 1 / (55 : ℝ) := by
  simpa only [Nat.cast_ofNat] using A36.noMixing55.cycleGraph (by decide) t j

example (k : ℕ) (t : ℝ) (j : Fin (7 * 3 ^ k)) :
    ∃ i, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • (cycleGraph (7 * 3 ^ k)).adjMatrix ℂ) i j‖ ^ 2
      ≠ 1 / ((7 * 3 ^ k : ℕ) : ℝ) := by
  have hk : 0 < 3 ^ k := by positivity
  exact (A36.noMixing_seven_mul_three_pow k).cycleGraph (by omega) t j

example {n : ℕ} (hn : 5 ≤ n) (hc : Even n ∨ n.primeFactors.card ≤ 3) (t : ℝ) (j : Fin n) :
    ∃ i : Fin n, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • (cycleGraph n).adjMatrix ℂ) i j‖ ^ 2
      ≠ 1 / (n : ℝ) :=
  A36.cycleGraph_noMixing_three_factors hn hc t j

example {n : ℕ} (lo : 3 ≤ n) (hi : n < 1155) :
    (∃ t : ℝ, ∀ i j : Fin n, ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 = 1 / (n : ℝ)) ↔
        n = 3 ∨ n = 4 :=
  A36.cycleGraph_mixing_iff_of_lt_1155 lo hi

example {n : ℕ} (hn : 5 ≤ n) (hc : Even n ∨ n.primeFactors.card ≤ 4 ∨ 3 ∣ n ∧ n.primeFactors.card ≤ 5) (t : ℝ) (j : Fin n) :
    ∃ i : Fin n, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • (cycleGraph n).adjMatrix ℂ) i j‖ ^ 2
      ≠ 1 / (n : ℝ) :=
  A36.cycleGraph_noMixing_four_factors hn hc t j

example {n : ℕ} (lo : 3 ≤ n) (hi : n < 85085) :
    (∃ t : ℝ, ∀ i j : Fin n, ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 = 1 / (n : ℝ)) ↔
        n = 3 ∨ n = 4 :=
  A36.cycleGraph_mixing_iff_of_lt_85085 lo hi

example {n : ℕ} (hn : 5 ≤ n) (hc : Even n ∨ n.primeFactors.card ≤ 5) (t : ℝ) (j : Fin n) :
    ∃ i : Fin n, ‖NormedSpace.exp (((t : ℂ) * Complex.I) • (cycleGraph n).adjMatrix ℂ) i j‖ ^ 2
      ≠ 1 / (n : ℝ) :=
  A36.cycleGraph_noMixing_five_factors hn hc t j

example {n : ℕ} (lo : 3 ≤ n) (hi : n < 255255) :
    (∃ t : ℝ, ∀ i j : Fin n, ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 = 1 / (n : ℝ)) ↔
        n = 3 ∨ n = 4 :=
  A36.cycleGraph_mixing_iff_of_lt_255255 lo hi
