module

public import LeanPlayground.A36.Candidates
public import LeanPlayground.A36.AlgebraicTime
public import LeanPlayground.A36.CycleGraph
public import LeanPlayground.A36.Small
public import LeanPlayground.A36.Transcendence
public import LeanPlayground.A36.Even
public import LeanPlayground.A36.ThreePrime.Algebraicity
public import LeanPlayground.A36.Cycle35.Algebraicity
public import LeanPlayground.A36.Cycle55.Algebraicity
public import LeanPlayground.A36.Cycle65.Algebraicity
public import LeanPlayground.A36.Uncertainty
public import LeanPlayground.A36.FiveThree.Algebraicity
public import LeanPlayground.A36.SevenThree.Algebraicity
public import LeanPlayground.A36.SevenThree.Paired
public import LeanPlayground.A36.Separation
public import LeanPlayground.A36.LayerPairing
public import LeanPlayground.A36.Tangent.Rank
public import LeanPlayground.A36.Tangent.Gaps
public import LeanPlayground.A36.HalfRank.Basis
public import LeanPlayground.A36.HalfRank.Lower
public import LeanPlayground.A36.HalfRank.Totient
public import LeanPlayground.A36.Flags.Three
public import LeanPlayground.A36.Flags.Four
public import LeanPlayground.A36.Flags.FiveShape
public import LeanPlayground.A36.Rows.Exclude
public import LeanPlayground.A36.Levi.Exclude
public import LeanPlayground.A36.Mirror.Bound
public import LeanPlayground.A36.Moment.Thirteen
public import LeanPlayground.A36.Flags.Coordinates
public import LeanPlayground.A36.Flags.Primitive
public import LeanPlayground.A36.Flags.MDS
public import LeanPlayground.A36.Flags.Grid
public import Diaz.Mirror.gelfond_schneider

/-!
# Exact non-mixing results for A36

The starting vertex is arbitrary. At every real time at least one entry
of the corresponding column of the matrix exponential has the wrong
squared modulus. These theorems give no quantitative lower bound on the deviation.
-/

@[expose] public section

namespace A36

/-- A restriction on the time parameter for all orders, including 3 and 4. -/
theorem mixing_time_transcendental {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {t : ℝ} (j : ZMod n) (h : ∀ i, ‖transition n t i j‖ ^ 2 = 1 / (n : ℝ)) :
    Transcendental ℚ t := by
  intro ht
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact not_uniform_zero (by omega) ((transition_uniform_iff 0 j).mp h)
  have hp := transcendental_probability hn ht ht0 j j
  rw [h] at hp
  apply hp
  simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
    isAlgebraic_ratCast ℚ (A := ℝ) (1 / (n : ℚ))

/-- Sufficient condition independent of the method used to prove algebraicity. -/
theorem noMixing_of_algebraic {n : ℕ} [NeZero n] (hn : n = 5 ∨ 7 ≤ n)
    (ha : ∀ t : ℝ, Uniform (phase (n := n) t) → ∀ j : ZMod n, IsAlgebraic ℚ (phase t j)) :
    NoMixing n := by
  intro t j
  by_contra! he
  have hu := (transition_uniform_iff t j).mp he
  have ht := time_eq_zero_of_algebraic GelfondSchneider.gelfond_schneider hn t
    (ha t hu 0) (ha t hu 1)
  subst t
  exact not_uniform_zero (by omega) hu

/-- For other lengths, it suffices to eliminate the surviving supports over
fields of any one prime characteristic. The divisors specify the row tests. -/
theorem noMixing_of_patterns {n : ℕ} [NeZero n] (hn : n = 5 ∨ 7 ≤ n)
    (p : ℕ) [Fact p.Prime] (D : List ℕ) (hne : D ≠ [])
    (hd : ∀ d ∈ D, 0 < d ∧ d < n ∧ (n / d) * d = n)
    (he : ∀ (K : Type) [Field K] [CharP K p], Patterns.Eliminates n D K) :
    NoMixing n :=
  noMixing_of_algebraic hn (algebraic_of_patterns p D hne hd fun V hc => by
    let := hc
    exact he (IsLocalRing.ResidueField V))

/-- No prime power of order at least five admits exact uniform mixing. -/
theorem noMixing_primePow {n : ℕ} [NeZero n] (h : IsPrimePow n) (hn : 5 ≤ n) :
    NoMixing n := by
  have h6 : n ≠ 6 := fun he => (by decide +kernel : ¬ IsPrimePow 6) (he ▸ h)
  exact noMixing_of_algebraic (by omega) (algebraic_of_uniform_primePow h)

theorem noMixing15 : NoMixing 15 :=
  noMixing_of_algebraic (by decide) algebraic_of_uniform_fifteen

/-- The two intersecting partitions modulo three and seven suffice for the 21-cycle. -/
theorem noMixing21 : NoMixing 21 :=
  noMixing_of_algebraic (by decide) algebraic_of_uniform_twentyOne

/-- The 25-cycle is an instance of the prime-power theorem. -/
theorem noMixing25 : NoMixing 25 :=
  noMixing_primePow (by decide +kernel) (by decide)

theorem noMixing_even {n : ℕ} [NeZero n] (h : Even n) (hn : 5 ≤ n) : NoMixing n := by
  by_cases h6 : n = 6
  · subst n
    intro t j
    by_contra! he
    exact no_uniform_six t ((transition_uniform_iff t j).mp he)
  exact noMixing_of_algebraic (by omega) (even_algebraic h)

/-- A cycle of length three times a prime power does not mix.
The powers of two and three use the earlier theorems. -/
theorem noMixing_three_mul_primePow {m : ℕ} [NeZero (3*m)] (hm : IsPrimePow m) :
    NoMixing (3 * m) := by
  obtain ⟨p, k, hp, rfl⟩ := (isPrimePow_iff_pow_succ m).mp hm
  have hpr := Nat.prime_iff.mpr hp
  have h2 : 2 ≤ p := hpr.two_le
  have hm2 : 2 ≤ p ^ (k+1) := h2.trans (Nat.le_self_pow (by omega) _)
  by_cases he : p = 2
  · subst p
    exact noMixing_even (Even.mul_left (even_two.pow_of_ne_zero (by omega)) _) (by omega)
  by_cases h3 : p = 3
  · subst p
    apply noMixing_primePow _ (by omega)
    rw [mul_comm, ← pow_succ]
    exact (isPrimePow_iff_pow_succ _).mpr ⟨3, k+1, hp, rfl⟩
  have : Fact p.Prime := ⟨hpr⟩
  have : NeZero p := ⟨hpr.ne_zero⟩
  have hmp : 3 < p ^ (k+1) := lt_of_lt_of_le (by omega : 3 < p) (Nat.le_self_pow (by omega) _)
  rw [pow_succ] at hmp
  simpa only [pow_succ] using noMixing_of_algebraic (n := 3 * (p ^ k * p)) (by omega)
    (ThreePrime.algebraic (by omega) ⟨k, rfl⟩)

theorem noMixing33 : NoMixing 33 :=
  noMixing_three_mul_primePow (m := 11) (by decide +kernel)

theorem noMixing35 : NoMixing 35 :=
  noMixing_of_algebraic (by decide) Cycle35.algebraic

/-- Five times an arbitrary power of three, including the zeroth power. -/
theorem noMixing_five_mul_three_pow (k : ℕ) : NoMixing (5 * 3 ^ k) := by
  cases k with
  | zero => exact noMixing_primePow (by decide +kernel) (by decide)
  | succ k =>
    have hpos : 0 < 3 ^ k := by positivity
    simpa only [pow_succ] using noMixing_of_algebraic (n := 5 * (3 ^ k * 3)) (by omega)
      (FiveThree.algebraic ⟨k, rfl⟩)

theorem noMixing45 : NoMixing 45 :=
  noMixing_five_mul_three_pow 2

theorem noMixing55 : NoMixing 55 :=
  noMixing_of_algebraic (by decide) Cycle55.algebraic

/-- Seven times a power of three. Both extreme Fourier layers are needed
for the argument with an unbounded number of ternary blocks. -/
theorem noMixing_seven_mul_three_pow (k : ℕ) : NoMixing (7 * 3 ^ k) := by
  cases k with
  | zero => exact noMixing_primePow (by decide +kernel) (by decide)
  | succ k =>
    have hpos : 0 < 3 ^ k := by positivity
    simpa only [pow_succ] using noMixing_of_algebraic (n := 7 * (3 ^ k * 3)) (by omega)
      (SevenThree.paired_algebraic ⟨k, rfl⟩)

/-- A shorter one-sided proof suffices for the 63-cycle. -/
theorem noMixing63 : NoMixing 63 :=
  noMixing_of_algebraic (by decide) (SevenThree.algebraic (d := 3) (by decide) ⟨1, rfl⟩)

theorem noMixing65 : NoMixing 65 :=
  noMixing_of_algebraic (by decide) Cycle65.algebraic

/-- In every remaining case a counterexample would furnish a complex
Fourier witness satisfying the integer relations among the eigenvalues. -/
theorem witness_of_mixing {n : ℕ} [NeZero n] (hn : 5 ≤ n) (h : ¬ NoMixing n) :
    ∃ f : ZMod n → ℂ, SparseFourierWitness f := by
  have h6 : n ≠ 6 := by
    rintro rfl
    exact h (noMixing_even (by decide) hn)
  unfold NoMixing at h
  push Not at h
  obtain ⟨t, j, hu⟩ := h
  exact witness_of_uniform (by omega) t ((transition_uniform_iff t j).mp hu)

/-- For odd lengths, two obstructions to separating a chosen base index
suffice. Only the three displayed eigenvalues need to be distinct. -/
theorem noMixing_of_no_split {n : ℕ} [NeZero n] (hn : Odd n) (hsize : 5 ≤ n)
    {a b c : ZMod n} (hab : eigenvalue a ≠ eigenvalue b) (hac : eigenvalue a ≠ eigenvalue c)
    (hbc : eigenvalue b ≠ eigenvalue c) (hb : ¬ SpectralSplit a b)
    (hc : ¬ SpectralSplit a c) : NoMixing n := by
  intro t j
  by_contra! h
  have hu := (transition_uniform_iff t j).mp h
  have ht : t ≠ 0 := by
    rintro rfl
    exact not_uniform_zero (by omega) hu
  exact (split_of_uniform hn ht hu hab hac hbc).elim hb hc

/-- Collect the original families in the classification through length 32. -/
theorem noMixing_of_family {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    (family : Even n ∨ IsPrimePow n ∨ n = 15 ∨ n = 21) : NoMixing n := by
  rcases family with he | hp | rfl | rfl
  · exact noMixing_even he hn
  · exact noMixing_primePow hp hn
  · exact noMixing15
  · exact noMixing21

/-- Combine the length families without requiring a search bound. -/
theorem noMixing_supported {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    (family : Even n ∨ IsPrimePow n ∨ (∃ m, IsPrimePow m ∧ n = 3 * m) ∨
      n = 35 ∨ (∃ k : ℕ, n = 5 * 3 ^ k) ∨ n = 55 ∨
      (∃ k : ℕ, n = 7 * 3 ^ k) ∨ n = 65) : NoMixing n := by
  rcases family with he | hp | ⟨m, hm, rfl⟩ | rfl | ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ | rfl
  · exact noMixing_even he hn
  · exact noMixing_primePow hp hn
  · exact noMixing_three_mul_primePow hm
  · exact noMixing35
  · exact noMixing_five_mul_three_pow k
  · exact noMixing55
  · exact noMixing_seven_mul_three_pow k
  · exact noMixing65

/-- A version entirely in terms of Mathlib's graph, matrix and exponential. -/
theorem cycleGraph_noMixing {n : ℕ} (hn : 5 ≤ n)
    (family : Even n ∨ IsPrimePow n ∨ (∃ m, IsPrimePow m ∧ n = 3 * m) ∨
      n = 35 ∨ (∃ k : ℕ, n = 5 * 3 ^ k) ∨ n = 55 ∨
      (∃ k : ℕ, n = 7 * 3 ^ k) ∨ n = 65) (t : ℝ) (j : Fin n) :
    ∃ i : Fin n, ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (SimpleGraph.cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 ≠ 1 / (n : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  exact (noMixing_supported hn family).cycleGraph (by omega) t j

/-- Mixing at order at least five would require four distinct odd prime factors. -/
theorem prime_factors_of_mixing {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {t : ℝ} (j : ZMod n) (hu : ∀ i, ‖transition n t i j‖ ^ 2 = 1 / (n : ℝ)) :
    Odd n ∧ 4 ≤ n.primeFactors.card ∧ 1155 ≤ n ∧ Flags.Obstruction n := by
  have h : ¬ NoMixing n := fun hm => by
    obtain ⟨i, hi⟩ := hm t j
    exact hi (hu i)
  have ho := Nat.not_even_iff_odd.mp fun he => h (noMixing_even he hn)
  have hm : ¬ IsPrimePow n := fun hp => h (noMixing_primePow hp hn)
  have hz := (transition_uniform_iff _ j).mp hu
  have ht : t ≠ 0 := by
    rintro rfl
    exact not_uniform_zero (by omega) hz
  have H := Flags.obstruction (by omega) ho hm t ht hz
  have h4 : 4 ≤ n.primeFactors.card := by
    by_contra! hlt
    by_cases hc : n.primeFactors.card ≤ 2
    · exact Flags.no_two hn ho hm hc H
    exact Flags.no_three hn ho (by omega) H
  exact ⟨ho,h4,Flags.shape_four hn ho h4,H⟩

/-- All even orders and all orders with at most three distinct prime divisors,
with no restriction on the exponents. -/
theorem noMixing_three_factors {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    (h : Even n ∨ n.primeFactors.card ≤ 3) : NoMixing n := by
  intro t j
  by_contra! hu
  obtain ⟨ho,h4,_⟩ := prime_factors_of_mixing hn j hu
  exact h.elim (Nat.not_even_iff_odd.mpr ho) (by omega)

theorem noMixing_of_lt_1155 {n : ℕ} [NeZero n] (lo : 5 ≤ n) (hi : n < 1155) : NoMixing n := by
  intro t j
  by_contra! hu
  exact hi.not_ge (prime_factors_of_mixing lo j hu).2.2.1

theorem cycleGraph_noMixing_three_factors {n : ℕ} (hn : 5 ≤ n)
    (h : Even n ∨ n.primeFactors.card ≤ 3) (t : ℝ) (j : Fin n) :
    ∃ i : Fin n, ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (SimpleGraph.cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 ≠ 1 / (n : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  exact (noMixing_three_factors hn h).cycleGraph (by omega) t j

/-- Any surviving odd order has at least five distinct primes. If it is
divisible by three, it has at least six. -/
theorem factor_threshold_of_mixing {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {t : ℝ} (j : ZMod n) (hu : ∀ i, ‖transition n t i j‖ ^ 2 = 1 / (n : ℝ)) :
    Odd n ∧ 5 ≤ n.primeFactors.card ∧ (3 ∣ n → 6 ≤ n.primeFactors.card) ∧
      85085 ≤ n ∧ Flags.Obstruction n := by
  obtain ⟨ho,h4,hn',h⟩ := prime_factors_of_mixing hn j hu
  have h5 : 5 ≤ n.primeFactors.card := by
    by_contra! hc
    exact Flags.no_four hn ho (by omega) h
  have h6 (h3 : 3 ∣ n) : 6 ≤ n.primeFactors.card := by
    by_contra! hc
    exact (Flags.five_ratio hn ho (by omega)).not_gt
      ((Flags.multiple_three ho hn' h3 h).2 (Flags.shape_five hn ho h5))
  refine ⟨ho,h5,h6,?_,h⟩
  by_cases h3 : 3 ∣ n
  · exact le_trans (by decide) (Flags.shape_six hn ho (h6 h3))
  exact Flags.shape_five_not_three hn ho h5 h3

theorem noMixing_four_factors {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    (h : Even n ∨ n.primeFactors.card ≤ 4 ∨ 3 ∣ n ∧ n.primeFactors.card ≤ 5) : NoMixing n := by
  intro t j
  by_contra! hu
  obtain ⟨ho,h5,h6,_⟩ := factor_threshold_of_mixing hn j hu
  rcases h with he | hc | ⟨hd,hc⟩
  · exact Nat.not_even_iff_odd.mpr ho he
  · omega
  exact hc.not_gt (h6 hd)

theorem cycleGraph_noMixing_four_factors {n : ℕ} (hn : 5 ≤ n)
    (h : Even n ∨ n.primeFactors.card ≤ 4 ∨ 3 ∣ n ∧ n.primeFactors.card ≤ 5)
    (t : ℝ) (j : Fin n) :
    ∃ i : Fin n, ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (SimpleGraph.cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 ≠ 1 / (n : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  exact (noMixing_four_factors hn h).cycleGraph (by omega) t j

theorem noMixing_of_lt_85085 {n : ℕ} [NeZero n] (lo : 5 ≤ n) (hi : n < 85085) : NoMixing n := by
  intro t j
  by_contra! hu
  exact hi.not_ge (factor_threshold_of_mixing lo j hu).2.2.2.1

/-- All remaining orders have at least six distinct odd prime factors. -/
theorem six_primes_of_mixing {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {t : ℝ} (j : ZMod n) (hu : ∀ i, ‖transition n t i j‖ ^ 2 = 1 / (n : ℝ)) :
    Odd n ∧ 6 ≤ n.primeFactors.card ∧ 255255 ≤ n ∧ Flags.Obstruction n := by
  obtain ⟨ho,h5,_,_,h⟩ := factor_threshold_of_mixing hn j hu
  have h6 : 6 ≤ n.primeFactors.card := by
    by_contra! hc
    exact Rows.no_five hn ho (by omega) h
  exact ⟨ho,h6,Flags.shape_six hn ho h6,h⟩

theorem noMixing_five_factors {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    (h : Even n ∨ n.primeFactors.card ≤ 5) : NoMixing n := by
  intro t j
  by_contra! hu
  obtain ⟨ho,h6,_⟩ := six_primes_of_mixing hn j hu
  exact h.elim (Nat.not_even_iff_odd.mpr ho) (by omega)

theorem cycleGraph_noMixing_five_factors {n : ℕ} (hn : 5 ≤ n)
    (h : Even n ∨ n.primeFactors.card ≤ 5) (t : ℝ) (j : Fin n) :
    ∃ i : Fin n, ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (SimpleGraph.cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 ≠ 1 / (n : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  exact (noMixing_five_factors hn h).cycleGraph (by omega) t j

theorem noMixing_of_lt_255255 {n : ℕ} [NeZero n] (lo : 5 ≤ n) (hi : n < 255255) : NoMixing n := by
  intro t j
  by_contra! hu
  exact hi.not_ge (six_primes_of_mixing lo j hu).2.2.1

/-- The original finite coverage check, retained independently of later cases. -/
theorem noMixing_of_lt_33 {n : ℕ} [NeZero n] (lo : 5 ≤ n) (hi : n < 33) : NoMixing n := by
  have cover : ∀ m ∈ List.range 33, 5 ≤ m →
      Even m ∨ IsPrimePow m ∨ m = 15 ∨ m = 21 := by decide +kernel
  exact noMixing_of_family lo (cover n (List.mem_range.mpr hi) lo)

/-- Only membership in the families is checked by finite computation. -/
theorem noMixing_of_lt_77 {n : ℕ} [NeZero n] (lo : 5 ≤ n) (hi : n < 77) : NoMixing n := by
  have cover : ∀ m ∈ List.range 77, 5 ≤ m →
      Even m ∨ IsPrimePow m ∨ (m % 3 = 0 ∧ IsPrimePow (m / 3)) ∨
      m = 35 ∨ m = 45 ∨ m = 55 ∨ m = 63 ∨ m = 65 := by
    decide +kernel
  rcases cover n (List.mem_range.mpr hi) lo with he | hp | ⟨hd, hm⟩ | rfl | rfl | rfl | rfl | rfl
  · exact noMixing_even he lo
  · exact noMixing_primePow hp lo
  · exact noMixing_supported lo (.inr (.inr (.inl ⟨n/3, hm, by omega⟩)))
  · exact noMixing35
  · exact noMixing45
  · exact noMixing55
  · exact noMixing63
  · exact noMixing65

theorem noMixing_of_lt_65 {n : ℕ} [NeZero n] (lo : 5 ≤ n) (hi : n < 65) : NoMixing n :=
  noMixing_of_lt_77 lo (by omega)

theorem noMixing_of_lt_55 {n : ℕ} [NeZero n] (lo : 5 ≤ n) (hi : n < 55) : NoMixing n :=
  noMixing_of_lt_77 lo (by omega)

open scoped Real

theorem mixing_three (j i : ZMod 3) :
    ‖transition 3 (2 * π / 9) i j‖ ^ 2 = 1 / (3 : ℝ) :=
  (transition_uniform_iff _ j).mpr uniform_three i

theorem mixing_four (j i : ZMod 4) :
    ‖transition 4 (π / 4) i j‖ ^ 2 = 1 / (4 : ℝ) :=
  (transition_uniform_iff _ j).mpr uniform_four i

/-- Complete classification through length 255254, from any specified starting vertex. -/
theorem mixing_iff_of_lt_255255 {n : ℕ} [NeZero n] (lo : 3 ≤ n) (hi : n < 255255) (j : ZMod n) :
    (∃ t : ℝ, ∀ i, ‖transition n t i j‖ ^ 2 = 1 / (n : ℝ)) ↔ n = 3 ∨ n = 4 := by
  constructor
  · rintro ⟨t, ht⟩
    by_contra h
    obtain ⟨i, hi⟩ := noMixing_of_lt_255255 (by omega) hi t j
    exact hi (ht i)
  · rintro (rfl | rfl)
    · exact ⟨2 * π / 9, by simpa using mixing_three j⟩
    · exact ⟨π / 4, by simpa using mixing_four j⟩

/-- Complete classification through length 85084, from any specified starting vertex. -/
theorem mixing_iff_of_lt_85085 {n : ℕ} [NeZero n] (lo : 3 ≤ n) (hi : n < 85085) (j : ZMod n) :
    (∃ t : ℝ, ∀ i, ‖transition n t i j‖ ^ 2 = 1 / (n : ℝ)) ↔ n = 3 ∨ n = 4 :=
  mixing_iff_of_lt_255255 lo (by omega) j

/-- Complete classification through length 1154, from any specified starting vertex. -/
theorem mixing_iff_of_lt_1155 {n : ℕ} [NeZero n] (lo : 3 ≤ n) (hi : n < 1155) (j : ZMod n) :
    (∃ t : ℝ, ∀ i, ‖transition n t i j‖ ^ 2 = 1 / (n : ℝ)) ↔ n = 3 ∨ n = 4 :=
  mixing_iff_of_lt_85085 lo (by omega) j

/-- Complete classification through length 76, from any specified starting vertex. -/
theorem mixing_iff_of_lt_77 {n : ℕ} [NeZero n] (lo : 3 ≤ n) (hi : n < 77) (j : ZMod n) :
    (∃ t : ℝ, ∀ i, ‖transition n t i j‖ ^ 2 = 1 / (n : ℝ)) ↔ n = 3 ∨ n = 4 := by
  constructor
  · rintro ⟨t, ht⟩
    by_contra h
    obtain ⟨i, hi⟩ := noMixing_of_lt_77 (by omega) hi t j
    exact hi (ht i)
  · rintro (rfl | rfl)
    · exact ⟨2 * π / 9, by simpa using mixing_three j⟩
    · exact ⟨π / 4, by simpa using mixing_four j⟩

theorem mixing_iff_of_lt_65 {n : ℕ} [NeZero n] (lo : 3 ≤ n) (hi : n < 65) (j : ZMod n) :
    (∃ t : ℝ, ∀ i, ‖transition n t i j‖ ^ 2 = 1 / (n : ℝ)) ↔ n = 3 ∨ n = 4 :=
  mixing_iff_of_lt_77 lo (by omega) j

theorem mixing_iff_of_lt_55 {n : ℕ} [NeZero n] (lo : 3 ≤ n) (hi : n < 55) (j : ZMod n) :
    (∃ t : ℝ, ∀ i, ‖transition n t i j‖ ^ 2 = 1 / (n : ℝ)) ↔ n = 3 ∨ n = 4 :=
  mixing_iff_of_lt_77 lo (by omega) j

theorem mixing_iff_of_lt_33 {n : ℕ} [NeZero n] (lo : 3 ≤ n) (hi : n < 33) (j : ZMod n) :
    (∃ t : ℝ, ∀ i, ‖transition n t i j‖ ^ 2 = 1 / (n : ℝ)) ↔ n = 3 ∨ n = 4 :=
  mixing_iff_of_lt_77 lo (by omega) j

/-- Classification through 255254 in the all-vertices formulation of A36.
The witnessing time is common to all starting vertices. -/
theorem cycleGraph_mixing_iff_of_lt_255255 {n : ℕ} (lo : 3 ≤ n) (hi : n < 255255) :
    (∃ t : ℝ, ∀ i j : Fin n, ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (SimpleGraph.cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 =
        1 / (n : ℝ)) ↔ n = 3 ∨ n = 4 := by
  constructor
  · rintro ⟨t, ht⟩
    by_contra h
    have : NeZero n := ⟨by omega⟩
    obtain ⟨i, hi⟩ := (noMixing_of_lt_255255 (by omega) hi).cycleGraph lo t 0
    exact hi (ht i 0)
  · rintro (rfl | rfl)
    · refine ⟨2 * π / 9, fun i j => ?_⟩
      rw [show (SimpleGraph.cycleGraph 3).adjMatrix ℂ = adjacency 3 from adjacency_cycleGraph 0]
      simpa only [Nat.cast_ofNat, transition] using! mixing_three j i
    · refine ⟨π / 4, fun i j => ?_⟩
      rw [show (SimpleGraph.cycleGraph 4).adjMatrix ℂ = adjacency 4 from adjacency_cycleGraph 1]
      simpa only [Nat.cast_ofNat, transition] using! mixing_four j i

/-- Classification through 85084 in the all-vertices formulation of A36.
The witnessing time is common to all starting vertices. -/
theorem cycleGraph_mixing_iff_of_lt_85085 {n : ℕ} (lo : 3 ≤ n) (hi : n < 85085) :
    (∃ t : ℝ, ∀ i j : Fin n, ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (SimpleGraph.cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 =
        1 / (n : ℝ)) ↔ n = 3 ∨ n = 4 :=
  cycleGraph_mixing_iff_of_lt_255255 lo (by omega)

/-- Classification through 1154 in the all-vertices formulation of A36.
The witnessing time is common to all starting vertices. -/
theorem cycleGraph_mixing_iff_of_lt_1155 {n : ℕ} (lo : 3 ≤ n) (hi : n < 1155) :
    (∃ t : ℝ, ∀ i j : Fin n, ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (SimpleGraph.cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 =
        1 / (n : ℝ)) ↔ n = 3 ∨ n = 4 :=
  cycleGraph_mixing_iff_of_lt_85085 lo (by omega)

/-- Classification through 76 in the all-vertices formulation of A36.
The witnessing time is common to all starting vertices. -/
theorem cycleGraph_mixing_iff_of_lt_77 {n : ℕ} (lo : 3 ≤ n) (hi : n < 77) :
    (∃ t : ℝ, ∀ i j : Fin n, ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (SimpleGraph.cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 =
        1 / (n : ℝ)) ↔ n = 3 ∨ n = 4 := by
  constructor
  · rintro ⟨t, ht⟩
    by_contra h
    have : NeZero n := ⟨by omega⟩
    obtain ⟨i, hi⟩ := (noMixing_of_lt_77 (by omega) hi).cycleGraph lo t 0
    exact hi (ht i 0)
  · rintro (rfl | rfl)
    · refine ⟨2 * π / 9, fun i j => ?_⟩
      rw [show (SimpleGraph.cycleGraph 3).adjMatrix ℂ = adjacency 3 from adjacency_cycleGraph 0]
      simpa only [Nat.cast_ofNat, transition] using! mixing_three j i
    · refine ⟨π / 4, fun i j => ?_⟩
      rw [show (SimpleGraph.cycleGraph 4).adjMatrix ℂ = adjacency 4 from adjacency_cycleGraph 1]
      simpa only [Nat.cast_ofNat, transition] using! mixing_four j i

theorem cycleGraph_mixing_iff_of_lt_65 {n : ℕ} (lo : 3 ≤ n) (hi : n < 65) :
    (∃ t : ℝ, ∀ i j : Fin n, ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (SimpleGraph.cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 =
        1 / (n : ℝ)) ↔ n = 3 ∨ n = 4 :=
  cycleGraph_mixing_iff_of_lt_77 lo (by omega)

theorem cycleGraph_mixing_iff_of_lt_55 {n : ℕ} (lo : 3 ≤ n) (hi : n < 55) :
    (∃ t : ℝ, ∀ i j : Fin n, ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (SimpleGraph.cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 =
        1 / (n : ℝ)) ↔ n = 3 ∨ n = 4 :=
  cycleGraph_mixing_iff_of_lt_77 lo (by omega)

/-- Necessary conditions for any still-unexcluded mixing event. -/
theorem remaining_of_mixing {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {t : ℝ} (j : ZMod n) (hu : ∀ i, ‖transition n t i j‖ ^ 2 = 1 / (n : ℝ)) :
    77 ≤ n ∧ Odd n ∧ ¬ IsPrimePow n ∧ (∀ m, IsPrimePow m → n ≠ 3 * m) ∧
    (∀ k : ℕ, n ≠ 5 * 3 ^ k) ∧ (∀ k : ℕ, n ≠ 7 * 3 ^ k) ∧ Transcendental ℚ t ∧
    IsAlgebraic ℚ (ThreePrime.transform (phase (n := n) t) 0 / phase t (0 : ZMod n)) ∧
    (∃ f : ZMod n → ℂ, SparseFourierWitness f) ∧
    ∀ a b c : ZMod n, eigenvalue a ≠ eigenvalue b → eigenvalue a ≠ eigenvalue c →
      eigenvalue b ≠ eigenvalue c → SpectralSplit a b ∨ SpectralSplit a c := by
  have h : ¬ NoMixing n := fun hm => by
    obtain ⟨i, hi⟩ := hm t j
    exact hi (hu i)
  have hodd := Nat.not_even_iff_odd.mp fun he => h (noMixing_even he hn)
  have hz := (transition_uniform_iff _ j).mp hu
  have ht : t ≠ 0 := by
    rintro rfl
    exact not_uniform_zero (by omega) hz
  have hle : 77 ≤ n := le_of_not_gt fun hi => h (noMixing_of_lt_77 hn hi)
  exact ⟨hle, hodd,
    fun hp => h (noMixing_primePow hp hn),
    fun m hm he => h (noMixing_supported hn (.inr (.inr (.inl ⟨m, hm, he⟩)))),
    fun k he => h (noMixing_supported hn (.inr (.inr (.inr (.inr (.inl ⟨k, he⟩)))))),
    fun k he => h (noMixing_supported hn (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨k, he⟩)))))))),
    mixing_time_transcendental (by omega) j hu,
    algebraic_zero_ratio hodd _ (norm_phase t) (phase_neg t) hz, witness_of_mixing hn h,
    fun _ _ _ => split_of_uniform hodd ht hz⟩

/-- A possible counterexample to A36 must have a phase field with a
transcendence basis of size `r` satisfying `φ(n) ≤ 4r < n`. Both inequalities
refer to the same basis, chosen among the phases themselves. -/
theorem rank_interval_of_mixing {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {t : ℝ} (j : ZMod n) (hu : ∀ i, ‖transition n t i j‖ ^ 2 = 1 / (n : ℝ)) :
    ∃ (r : ℕ) (θ : Fin r → ℂ), n.totient ≤ 4 * r ∧ 4 * r < n ∧
      AlgebraicIndependent ℚ θ ∧ (∀ i, θ i ∈ Set.range (phase (n := n) t)) ∧
      ∀ z ∈ IntermediateField.adjoin ℚ (Set.range (phase (n := n) t)),
        IsAlgebraic (IntermediateField.adjoin ℚ (Set.range θ)) z := by
  obtain ⟨_,ho,hm,_⟩ := remaining_of_mixing hn j hu
  have hz := (transition_uniform_iff _ j).mp hu
  have ht : t ≠ 0 := by
    rintro rfl
    exact not_uniform_zero (by omega) hz
  obtain ⟨hl,hdiv⟩ := HalfRank.totient_lower (by omega) ho hm
  obtain ⟨r,θ,hr,hi,hsub,ha⟩ := HalfRank.phase_basis ho (by omega) t hz
  have := HalfRank.phase_lower (by omega) hl ht θ ha
  exact ⟨r,θ,by omega,hr,hi,hsub,ha⟩

/-! ## Classification for all cycle lengths -/

/-- No cycle of order at least five has an exactly uniform column at any real time. -/
theorem noMixing_all {n : ℕ} [NeZero n] (hn : 5 ≤ n) : NoMixing n := by
  intro t j
  by_contra! hu
  obtain ⟨ho,h6,_,hobs⟩ := six_primes_of_mixing hn j hu
  have hmirror : Moment.MirrorBound n := Mirror.bound ho
  have h13 := Moment.thirteen_primes (by omega) ho h6 hobs hmirror
  obtain ⟨r,θ,hr,_,hi,hθ,_⟩ := rank_interval_of_mixing hn j hu
  choose s hs using hθ
  have he : phase (n := n) t ∘ s = θ := funext hs
  have hz := (transition_uniform_iff t j).mp hu
  exact Levi.exclude (by omega) ho h13 hmirror hr (z := phase t)
    (fun _ hx => Levi.torus (by omega) t hz hx) s (he.symm ▸ hi)

/-- A36, with an arbitrary starting vertex and no restriction on the time. -/
theorem cycleGraph_noMixing_all {n : ℕ} (hn : 5 ≤ n) (t : ℝ) (j : Fin n) :
    ∃ i : Fin n, ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (SimpleGraph.cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 ≠ 1 / (n : ℝ) := by
  have : NeZero n := ⟨by omega⟩
  exact (noMixing_all hn).cycleGraph (by omega) t j

/-- Exactly the triangle and the square admit instantaneous uniform mixing
among simple cycles. The time in this statement is common to all columns. -/
theorem cycleGraph_mixing_iff {n : ℕ} (hn : 3 ≤ n) :
    (∃ t : ℝ, ∀ i j : Fin n, ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (SimpleGraph.cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 =
        1 / (n : ℝ)) ↔ n = 3 ∨ n = 4 := by
  constructor
  · rintro ⟨t,ht⟩
    by_contra h
    let j : Fin n := ⟨0,by omega⟩
    obtain ⟨i,hi⟩ := cycleGraph_noMixing_all (by omega) t j
    exact hi (ht i j)
  · intro h
    exact (cycleGraph_mixing_iff_of_lt_255255 hn (by omega)).mpr h

/-- The classification is unchanged when a strictly positive time is required. -/
theorem cycleGraph_mixing_iff_pos {n : ℕ} (hn : 3 ≤ n) :
    (∃ t : ℝ, 0 < t ∧ ∀ i j : Fin n, ‖NormedSpace.exp
      (((t : ℂ) * Complex.I) • (SimpleGraph.cycleGraph n).adjMatrix ℂ) i j‖ ^ 2 =
        1 / (n : ℝ)) ↔ n = 3 ∨ n = 4 := by
  constructor
  · rintro ⟨t,_,ht⟩
    exact (cycleGraph_mixing_iff hn).mp ⟨t,ht⟩
  · rintro (rfl | rfl)
    · refine ⟨2 * π / 9, by positivity, fun i j => ?_⟩
      rw [show (SimpleGraph.cycleGraph 3).adjMatrix ℂ = adjacency 3 from adjacency_cycleGraph 0]
      simpa only [Nat.cast_ofNat, transition] using! mixing_three j i
    · refine ⟨π / 4, by positivity, fun i j => ?_⟩
      rw [show (SimpleGraph.cycleGraph 4).adjMatrix ℂ = adjacency 4 from adjacency_cycleGraph 1]
      simpa only [Nat.cast_ofNat, transition] using! mixing_four j i

end A36
