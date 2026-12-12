module

public import LeanPlayground.E17.BellBank
public import LeanPlayground.E17.Collect

/-!
# Preparing the supply of Bell pairs

Use two successive dimension reductions with an intermediate quota of
`⌊49 b / 2⌋` qutrit pairs. Both quotas stay a positive linear distance
below their expected yields. The conversions leave the other registers
of the continuation untouched.
-/

@[expose] public noncomputable section
namespace E17.Weak

open Filter

/-- The trial count may itself involve rounding. A linear upper bound
on its growth and a linear gap below the mean suffice. -/
private theorem win_linear {p C g : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 < g)
    {n m : ℕ → ℕ} (h : ∀ᶠ b : ℕ in atTop,
      (n b : ℝ) ≤ C * b ∧ b * g ≤ (n b : ℝ) * p - m b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, 1 - ε ≤ win p (n b) (m b) := by
  have hd : 0 < ε * g ^ 2 := by positivity
  have ht : Tendsto (fun b : ℕ => (b : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [h, ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_ge_atTop (C / (ε * g ^ 2)))] with b hb hpos hlarge
  obtain ⟨hmax, hgap⟩ := hb
  have hg' := mul_pos hpos hg
  have hmoment := win_moment hp hp' (n b) (m b) (n b * p) (by linarith only [hgap, hg'])
  rw [sub_self, zero_pow (by decide : 2 ≠ 0), zero_add] at hmoment
  have hw := (win_bounds hp hp' (n b) (m b)).2
  have htail : (1 - win p (n b) (m b)) * (b * g) ^ 2 ≤ ε * (b * g) ^ 2 := by
    calc
      _ ≤ (1 - win p (n b) (m b)) * (n b * p - m b) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg'.le hgap 2) (sub_nonneg.mpr hw)
      _ ≤ n b * p * (1 - p) := hmoment
      _ ≤ n b * p := mul_le_of_le_one_right (by positivity) (by linarith)
      _ ≤ n b := mul_le_of_le_one_right (Nat.cast_nonneg _) hp'
      _ ≤ C * b := hmax
      _ ≤ _ := by
        have h' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hlarge) hpos.le
        linarith only [h']
  have h' := le_of_mul_le_mul_right htail (pow_pos hg' 2)
  linarith only [h']

private def quota (b : ℕ) : ℕ := ⌊49 * (b : ℝ) / 2⌋₊

private theorem first_stage {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, 1 - ε ≤ win (fraction 3) (37 * b) (quota b) := by
  have hp := fraction_bounds (by decide : 2 ≤ 3)
  apply win_linear (C := 37) (g := 1 / 6) hp.1.le hp.2 (by norm_num) _ he
  refine Eventually.of_forall fun b => ?_
  have h : (quota b : ℝ) ≤ 49 * b / 2 := Nat.floor_le (by positivity)
  norm_num [fraction]
  linarith only [h]

private theorem second_stage {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, 1 - ε ≤ win (fraction 2) (quota b) (12 * b) := by
  have hp := fraction_bounds (by decide : 2 ≤ 2)
  apply win_linear (C := 25) (g := 1 / 8) hp.1.le hp.2 (by norm_num) _ he
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with b hb
  have hb' : (4 : ℝ) ≤ b := by exact_mod_cast hb
  have hu : (quota b : ℝ) ≤ 49 * b / 2 := Nat.floor_le (by positivity)
  have hl : 49 * b / 2 - 1 < (quota b : ℝ) := Nat.sub_one_lt_floor _
  norm_num [fraction]
  constructor <;> linarith only [hb', hu, hl]

private theorem combine {a b p m s : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a)
    (hp : 0 ≤ p ∧ p ≤ 1) (hw : 1 - b ≤ p) (hs : m * (1 - a) ≤ s) :
    m * (1 - (a + b)) ≤ p * s := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hs hp.1)
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hm
  linarith only [hw, mul_le_mul_of_nonneg_right hp.2 ha]

/-- For all sufficiently large batch counts, replace a supply of `12 * b`
singlets by `37 * b` copies in dimension four. This costs at most half
of the given error budget, independently of the continuation. -/
theorem seed (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ {J : Type} [Fintype J] [DecidableEq J] (T : Bi J)
      (k : ℕ) (s : ℝ), Score k (par (copies 2 (12 * b)) T) s →
        (2 : ℝ) ^ k * (1 - ε / 2) ≤ s →
        ∃ t, Score k (par (copies 4 (37 * b)) T) t ∧ (2 : ℝ) ^ k * (1 - ε) ≤ t := by
  have hε : 0 < ε / 4 := by positivity
  filter_upwards [first_stage hε, second_stage hε] with b h₁ h₂
  intro J _ _ T k s hs hl
  have h₃ := collect_aux (by decide : 2 ≤ 2) (quota b) (12 * b) T hs
  have h₄ := collect_aux (by decide : 2 ≤ 3) (37 * b) (quota b) T h₃
  refine ⟨_, h₄, ?_⟩
  have hp₂ := fraction_bounds (by decide : 2 ≤ 2)
  have hp₃ := fraction_bounds (by decide : 2 ≤ 3)
  have h := combine (by positivity) (by positivity)
    (win_bounds hp₂.1.le hp₂.2 _ _) h₂ hl
  have h' := combine (by positivity) (by positivity)
    (win_bounds hp₃.1.le hp₃.2 _ _) h₁ h
  rwa [show ε / 2 + ε / 4 + ε / 4 = ε by ring] at h'

end E17.Weak
