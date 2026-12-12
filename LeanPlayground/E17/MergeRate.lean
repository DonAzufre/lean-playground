module

public import LeanPlayground.E17.Results
public import LeanPlayground.E17.Truncate

/-!
# Removing the initial supply of Bell pairs

A protocol that produces `q` lower-dimensional copies per input at a cost of
`z` Bell pairs per input can pay for its own supply by distilling a separate
part of the input. Both parts grow with the total length. The argument uses
only achievable rates strictly below each supremum.
-/

@[expose] public noncomputable section
namespace E17.Merge
open Filter

/-- The assisted protocol can feed any subsequent distillation on its output. -/
def AssistedTransfer (d k : ℕ) (P c : ℝ) : Prop :=
  ∀ q : ℝ, 0 < q → q < P → ∀ z : ℝ, c < z → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, block k ⌊q * n⌋₊ l (ε / 2) →
      ∃ s, Score l (par (copies 2 ⌈z * n⌉₊) (copies d n)) s ∧
        (2 : ℝ)^l * (1 - ε) ≤ s

/-- Substituting a distilled approximation for the initial Bell pairs. -/
def Seeds (d : ℕ) : Prop :=
  ∀ {N n m l : ℕ} {ε s : ℝ}, 0 < ε → block d N m ((ε / 8)^2) →
    Score l (par (copies 2 m) (copies d n)) s → (2 : ℝ)^l * (1 - ε / 2) ≤ s →
    block d (N + n) l ε

variable {d k : ℕ} {P c : ℝ}

private theorem better {a : ℝ} (ha : 0 ≤ a) (hlt : a < D d) :
    ∃ t, a < t ∧ Achievable (block d) t := by
  have hn : (insert 0 {r | Achievable (block d) r} : Set ℝ).Nonempty :=
    ⟨0, Set.mem_insert _ _⟩
  obtain ⟨t, ht, h⟩ := exists_lt_of_lt_csSup hn hlt
  rcases ht with rfl | ht
  · exact (ha.not_gt h).elim
  exact ⟨_, h, ht⟩

private theorem remainder_grows {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ => n - ⌊α * n⌋₊) atTop atTop := by
  have hg : Tendsto (fun n : ℕ => (1 - α) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hα1)
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hg.eventually (eventually_ge_atTop (b : ℝ))] with n hn
  have hf : (⌊α * n⌋₊ : ℝ) ≤ α * n := Nat.floor_le (by positivity)
  have hh : b + ⌊α * n⌋₊ ≤ n := by
    exact_mod_cast (show (b : ℝ) + ⌊α * n⌋₊ ≤ n by linarith)
  exact Nat.le_sub_of_add_le hh

/-- Allocate the fraction `α` to the assisted protocol and the rest to its supply. -/
private theorem combine {α q z t s r : ℝ} (hd : 2 ≤ d)
    (hseed : Seeds d) (ha : AssistedTransfer d k P c)
    (hα : 0 < α) (hα1 : α < 1) (hq : 0 < q) (hqP : q < P)
    (hz : 0 < z) (hcz : c < z) (hr : 0 ≤ r) (hrt : r < q * t * α)
    (hsz : z * α < s * (1 - α)) (hs : Achievable (block d) s)
    (ht : Achievable (block k) t) : Achievable (block d) r := by
  have hdata := tendsto_nat_floor_mul_atTop α hα
  have htr := (tendsto_nat_floor_mul_atTop q hq).comp hdata
  have hg : Tendsto (fun n : ℕ => (q * t * α - r) * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hrt)
  refine ⟨hr, fun ε hε => ?_⟩
  filter_upwards [(remainder_grows hα hα1).eventually (hs.2 ((ε / 8)^2) (by positivity)),
    htr.eventually (ht.2 (ε / 2 / 2) (by positivity)),
    hdata.eventually (ha q hq hqP z hcz (ε / 2) (by positivity)),
    hg.eventually (eventually_ge_atTop (t * q + t))] with n seed target conv hround
  let b := ⌊α * n⌋₊
  have hf : (b : ℝ) ≤ α * n := Nat.floor_le (by positivity)
  have hbn : b ≤ n := by
    exact_mod_cast hf.trans (mul_le_of_le_one_left (by positivity) hα1.le)
  obtain ⟨m, hsm, hsb⟩ := seed
  have hm : ⌈z * b⌉₊ ≤ m := by
    apply Nat.ceil_le.mpr
    change s * ((n - b : ℕ) : ℝ) ≤ (m : ℝ) at hsm
    rw [Nat.cast_sub hbn] at hsm
    linarith only [hsm, mul_le_mul_of_nonneg_left hf hz.le, mul_le_mul_of_nonneg_left hf hs.1,
      mul_le_mul_of_nonneg_right hsz.le (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨l, hl, hbl⟩ := target
  obtain ⟨u, hu, hu'⟩ := conv l hbl
  refine ⟨l, ?_, ?_⟩
  · have hlo : α * n - 1 ≤ (b : ℝ) := (Nat.sub_one_lt_floor _).le
    have hhi : q * b - 1 ≤ (⌊q * b⌋₊ : ℝ) := (Nat.sub_one_lt_floor _).le
    change t * (⌊q * b⌋₊ : ℝ) ≤ (l : ℝ) at hl
    linarith only [hl, hround, mul_le_mul_of_nonneg_left hlo (mul_nonneg ht.1 hq.le),
      mul_le_mul_of_nonneg_left hhi ht.1]
  · have h := hseed hε (block_truncate hd hsb hm) hu hu'
    change block d (n - b + b) l ε at h
    rwa [Nat.sub_add_cancel hbn] at h

private theorem rate_pos (hd : 2 ≤ d) : 0 < D d := by
  have hd' : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  exact lt_of_lt_of_le (div_pos zero_lt_one (by linarith : 0 < (d : ℝ) - 1))
    (distill_lower hd)

/-- The cost of the initial entanglement subtracts from the gross output rate. -/
theorem net_rate (hd : 2 ≤ d) (hk : 2 ≤ k) (hc : 0 ≤ c)
    (hseed : Seeds d) (ha : AssistedTransfer d k P c) : P * D k - c ≤ D d := by
  by_contra! h
  have hd0 := rate_pos hd
  have hk0 := rate_pos hk
  obtain ⟨q, haq, hqP⟩ := exists_between
    (show (D d + c) / D k < P from (div_lt_iff₀ hk0).mpr (by linarith))
  have hq : 0 < q := lt_trans (by positivity) haq
  obtain ⟨t, hat, ht⟩ := better (a := (D d + c) / q) (by positivity)
    (show (D d + c) / q < D k from (div_lt_iff₀ hq).mpr
      (by linarith only [(div_lt_iff₀ hk0).mp haq]))
  obtain ⟨z, hcz, hzt⟩ := exists_between
    (show c < q * t - D d by linarith only [(div_lt_iff₀ hq).mp hat])
  have hz := hc.trans_lt hcz
  have hqt : D d + z < q * t := by linarith
  have hqt0 : 0 < q * t := lt_trans (by positivity) hqt
  obtain ⟨α, hlo, hhi⟩ := exists_between
    (show D d / (q * t) < D d / (D d + z) from
      div_lt_div_of_pos_left hd0 (by positivity) hqt)
  have hα : 0 < α := lt_trans (div_pos hd0 hqt0) hlo
  have hα1 : α < 1 := hhi.trans ((div_lt_one (by positivity)).mpr (by linarith))
  obtain ⟨s, hzs, hs⟩ := better (a := z * α / (1 - α)) (by positivity)
    (show z * α / (1 - α) < D d from (div_lt_iff₀ (sub_pos.mpr hα1)).mpr
      (by linarith only [(lt_div_iff₀ (by positivity : 0 < D d + z)).mp hhi]))
  obtain ⟨r, hr, hrt⟩ := exists_between
    (show D d < q * t * α by linarith only [(div_lt_iff₀ hqt0).mp hlo])
  have har := combine hd hseed ha hα hα1 hq hqP hz hcz (hd0.trans hr).le hrt
    ((div_lt_iff₀ (sub_pos.mpr hα1)).mp hzs) hs ht
  exact hr.not_ge (le_rate_of_achievable (rate_bddAbove (block_converse hd)) har)

end E17.Merge
