module

public import LeanPlayground.E17.BellBank

/-!
# Passing from complete batches to the asymptotic rate

Discard a prefix shorter than one batch. The resulting protocol handles
every input length, and the bounded loss disappears at each strictly
smaller rate.
-/

@[expose] public noncomputable section
namespace E17.Weak

open Filter
open scoped ComplexOrder

/-- Ignore any extra copies beyond the length required by the protocol. -/
theorem pad_block {d m n k : ℕ} {ε : ℝ} (hd : 2 ≤ d) (hmn : m ≤ n)
    (h : block d m k ε) : block d n k ε := by
  obtain ⟨s, hs, he⟩ := h
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hmn
  refine ⟨s, ?_, he⟩
  rw [Nat.add_comm, score_split]
  have hr := copies_state hd b
  have hp := hs.discard _ hr.1.isHermitian
  rwa [hr.2, Complex.one_re, one_mul] at hp

/-- A sequence of protocols on complete batches yields the ratio of the
output and input batch sizes as a lower bound on the rate. -/
theorem rate_of_batches {d N K : ℕ} (hd : 2 ≤ d) (hN : 0 < N)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop, block d (N * b) (K * b) ε) :
    (K : ℝ) / N ≤ D d := by
  by_contra! hlt
  obtain ⟨r, hr, hr'⟩ := exists_between hlt
  have hpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hg : Tendsto (fun n : ℕ => ((K : ℝ) / N - r) * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hr')
  have ht := tendsto_nat_floor_mul_atTop (N : ℝ)⁻¹ (inv_pos.mpr hpos)
  suffices Achievable (block d) r from
    hr.not_ge (le_rate_of_achievable (rate_bddAbove (block_converse hd)) this)
  refine ⟨(rate_nonneg _).trans hr.le, fun ε hε => ?_⟩
  filter_upwards [ht.eventually (hb ε hε), hg.eventually (eventually_ge_atTop (K : ℝ))]
    with n hblock hlarge
  let b := ⌊(N : ℝ)⁻¹ * n⌋₊
  have hlen : N * b ≤ n := by
    have h : (b : ℝ) ≤ (N : ℝ)⁻¹ * n := Nat.floor_le (by positivity)
    have h' := mul_le_mul_of_nonneg_left h hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h'
    exact_mod_cast h'
  refine ⟨K * b, ?_, pad_block hd hlen hblock⟩
  have hfloor : (N : ℝ)⁻¹ * n - 1 ≤ (b : ℝ) := (Nat.sub_one_lt_floor _).le
  rw [Nat.cast_mul]
  rw [div_eq_mul_inv] at hlarge
  linarith only [hlarge, mul_le_mul_of_nonneg_left hfloor (Nat.cast_nonneg K)]

theorem four_gain
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop, block 4 (4132 * b) (1386 * b) ε) :
    (1386 : ℝ) / 4132 ≤ D 4 := by
  have h := rate_of_batches (by decide : 2 ≤ 4) (by decide : 0 < 4132) hb
  norm_num at h ⊢
  exact h

theorem limit_gain
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop, block 4 (4132 * b) (1386 * b) ε) :
    (4158 : ℝ) / 4132 ≤ L := by
  have h := scaled_le_limit (by decide : 2 ≤ 4)
  norm_num at h
  linarith only [h, four_gain hb]

end E17.Weak
