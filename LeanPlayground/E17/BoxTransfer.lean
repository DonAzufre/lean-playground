module

public import LeanPlayground.E17.BoxBasic
public import LeanPlayground.E17.DistanceRate

/-!
# Reverse transfer for a restricted first instrument

If a protocol on n inputs can be played on m smaller inputs whenever
at least n-m of the slots can be filled for free, then it can use at
most the retained fraction of the smaller dimension's rate.
-/

@[expose] public noncomputable section
namespace E17.Box
open Filter

private theorem win_antitone {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) :
    Antitone (win p n) := by
  induction n with
  | zero =>
    rintro (_ | i) (_ | j) hij <;> simp_all
  | succ n ih =>
    rintro (_ | i) (_ | j) hij
    · exact le_rfl
    · rw [win_zero]
      exact (win_bounds hp hp' _ _).2
    · omega
    · rw [win_succ_succ, win_succ_succ]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le_succ hij)) hp)
        (mul_le_mul_of_nonneg_left (ih hij) (sub_nonneg.mpr hp'))

/-- With n = floor(q m), at most a fraction 1 - 1/q of the n slots
needs to be filled for free. This is strictly below 1 - p. -/
private theorem enough_slots {p q : ℝ} (hp : 0 < p) (hq : 1 < q) (hqp : q < 1/p) :
    ∀ᶠ m : ℕ in atTop, 1/2 ≤ win (1-p) ⌊q*m⌋₊ (⌊q*m⌋₊ - m) := by
  have hq0 := zero_lt_one.trans hq
  have h : p < 1/q := (lt_div_iff₀ hq0).mpr (by linarith only [(lt_div_iff₀ hp).mp hqp])
  have h0 : 0 ≤ 1-1/q := sub_nonneg.mpr ((div_le_iff₀ hq0).mpr (by linarith))
  have h1 : 1-1/q < 1-p := by linarith
  have h2 : 1-p ≤ 1 := by linarith
  have hwin := win_eventually h0 h1 h2 (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [(tendsto_nat_floor_mul_atTop q hq0).eventually hwin] with m hm
  let n := ⌊q*m⌋₊
  have hmn : m ≤ n := Nat.le_floor (le_mul_of_one_le_left (by positivity) hq.le)
  have hnm : (1/q) * n ≤ (m:ℝ) := by
    rw [one_div, inv_mul_le_iff₀ hq0]
    exact Nat.floor_le (by positivity)
  have hslots : n - m ≤ ⌊(1-1/q)*n⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_sub hmn]
    linarith only [hnm]
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at hm
  exact hm.trans (win_antitone (h0.trans h1.le) h2 n hslots)

/-- A reverse block simulation gives an upper bound on the rate of
protocols whose first instrument is supported on coordinate boxes. -/
theorem transfer_upper {d c : ℕ} (hc : 2 ≤ c) (hd : c < d)
    (ht : ∀ (n m k : ℕ) (ε : ℝ), 0 < ε →
      1/2 ≤ win (1-(((c:ℝ)-1)/(d-1))) n (n-m) →
      frontBlock d c n k (ε/4) → block c m k ε) :
    rate (frontBlock d c) ≤ (((c:ℝ)-1)/(d-1)) * D c := by
  let p := ((c:ℝ)-1)/(d-1)
  have hc' : (2:ℝ) ≤ c := by exact_mod_cast hc
  have hd' : (c:ℝ) < d := by exact_mod_cast hd
  have hp : 0 < p := div_pos (by linarith) (by linarith)
  have hp1 : p < 1 := (div_lt_one (by linarith : 0 < (d:ℝ)-1)).mpr (by linarith)
  have hD : 0 ≤ D c := rate_nonneg _
  apply csSup_le (s := insert 0 {r | Achievable (frontBlock d c) r}) ⟨0, Set.mem_insert _ _⟩
  rintro r (rfl | ⟨_, ha⟩)
  · exact mul_nonneg hp.le hD
  by_contra! hlt
  change p * D c < r at hlt
  have hr' : 0 < r := (mul_nonneg hp.le hD).trans_lt hlt
  obtain ⟨q, hq, hqp⟩ := exists_between (show max 1 (D c / r) < 1/p from
    max_lt ((lt_div_iff₀ hp).mpr (by linarith))
      ((div_lt_div_iff₀ hr' hp).mpr (by linarith)))
  obtain ⟨hq1, hqr⟩ := max_lt_iff.mp hq
  obtain ⟨s, hs, hs'⟩ := exists_between ((div_lt_iff₀ hr').mp hqr)
  suffices Achievable (block c) s from
    hs.not_ge (le_rate_of_achievable (rate_bddAbove (block_converse hc)) this)
  have hg : Tendsto (fun m : ℕ => (q*r-s) * m) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hs')
  refine ⟨hD.trans hs.le, fun ε hε => ?_⟩
  filter_upwards [enough_slots hp hq1 hqp, hg.eventually (eventually_gt_atTop r),
    (tendsto_nat_floor_mul_atTop q (zero_lt_one.trans hq1)).eventually (ha (ε/4) (by positivity))]
    with m hw hlarge hn
  obtain ⟨k,hk,hb⟩ := hn
  refine ⟨k, ?_, ht _ m k ε hε hw hb⟩
  linarith only [hk, hlarge, mul_lt_mul_of_pos_right (Nat.sub_one_lt_floor (q*m)) hr']

end E17.Box
