module

public import LeanPlayground.E17.BoxCover
public import LeanPlayground.E17.BoxTail
public import LeanPlayground.E17.BoxRate

/-!
# The binary rate survives a subexponential number of boxes

Even a coherent superposition over many boxes at each first outcome
loses fidelity exponentially above the binary threshold, provided
the growth of the number of boxes is subexponential.
-/
@[expose] public noncomputable section
namespace E17.Box
open Filter
open scoped Topology

variable {d : ℕ} {M : ℕ → ℕ} {r : ℝ}

/-- Subexponential growth, expressed without taking the logarithm of zero. -/
def Subexponential (M : ℕ → ℕ) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → Tendsto (fun n => (M n:ℝ) * a^n) atTop (𝓝 0)

theorem cover_decay (hd : 2 < d) (hr : 1/((d:ℝ)-1) < r) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ (M : ℕ → ℕ) (n k : ℕ) (δ : ℝ),
      r*n ≤ (k:ℝ) → covered d M n k δ → 1-δ ≤ (M n:ℝ)*a^n := by
  obtain ⟨a,ha,ha',hb⟩ := binary_decay hd hr
  refine ⟨a,ha,ha',fun M n k δ hk h => ?_⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^k)
  apply le_trans (h.bound hd.le)
  rw [mul_comm ((2:ℝ)^k), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb n k hk) (by positivity)

theorem cover_impossible (hd : 2 < d) (hm : Subexponential M)
    (hr : 1/((d:ℝ)-1) < r) {δ : ℝ} (hδ : δ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, r*n ≤ (k:ℝ) → ¬covered d M n k δ := by
  obtain ⟨a,ha,ha',hb⟩ := cover_decay hd hr
  filter_upwards [(hm a ha ha').eventually (gt_mem_nhds (sub_pos.mpr hδ))] with n hn
  exact fun k hk h => hn.not_ge (hb M n k δ hk h)

theorem cover_rate (hd : 2 < d) (hm : Subexponential M) (hm' : ∀ n, 1 ≤ M n) :
    fixedRate (covered d M) = 1/((d:ℝ)-1) := by
  let S := insert (0:ℝ) {r : ℝ | 0 ≤ r ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, covered d M n ⌊r*n⌋₊ δ}
  have hu : ∀ r ∈ S, r ≤ 1/((d:ℝ)-1) := by
    rintro r (rfl | ⟨_,h⟩)
    · have hd' : 2 < (d:ℝ) := by exact_mod_cast hd
      exact div_nonneg (by norm_num) (by linarith)
    by_contra! hr
    obtain ⟨q,hq,hq'⟩ := exists_between hr
    have ht := tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hq')
    obtain ⟨n,h₁,h₂,h₃⟩ := ((ht.eventually (eventually_ge_atTop 1)).and
      ((cover_impossible hd hm hq (by norm_num : (1:ℝ)/2 < 1)).and
      (h (1/2) (by norm_num)))).exists
    exact h₂ _ (by linarith only [h₁,Nat.sub_one_lt_floor (r*n)]) h₃
  refine le_antisymm (csSup_le ⟨0,Set.mem_insert _ _⟩ hu) ?_
  rw [← binary_rate hd]
  apply csSup_le_csSup (show BddAbove S from ⟨_,hu⟩) ⟨0,Set.mem_insert _ _⟩
  apply Set.insert_subset_insert
  rintro r ⟨hr,h⟩
  refine ⟨hr,fun δ hδ => ?_⟩
  filter_upwards [h δ hδ] with n hn
  exact hn.covered (hm' n)

end E17.Box
