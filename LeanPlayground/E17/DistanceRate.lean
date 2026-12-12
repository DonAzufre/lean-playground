module

public import LeanPlayground.E17.Operational
public import LeanPlayground.E17.Truncate

/-!
# Fixed target length and operational trace distance

The score convention can use any sufficiently large output. Taking the
supremum agrees with requesting exactly floor(r n) Bell pairs. This proof
also covers the closure of the protocol outputs in operational distance.
-/

@[expose] public noncomputable section
namespace E17
open Filter
open scoped Topology

def fixedRate (ok : ℕ → ℕ → ℝ → Prop) : ℝ :=
  sSup (insert 0 {r : ℝ | 0 ≤ r ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ok n ⌊r*n⌋₊ δ})

def LOCC (d : ℕ) := fixedRate (prepares d)
def LOCCClosure (d : ℕ) := fixedRate (preparesClosure d)

private theorem fixed_eq {d : ℕ} (hd : 2 ≤ d) (ok : ℕ → ℕ → ℝ → Prop)
    (intro_ok : ∀ n k δ, prepares d n k δ → ok n k δ)
    (elim_ok : ∀ n k δ, 0 < δ → ok n k (δ/2) → block d n k δ) :
    fixedRate ok = D d := by
  let S := insert (0 : ℝ) {r : ℝ | 0 ≤ r ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, ok n ⌊r*n⌋₊ δ}
  have uf : ∀ r ∈ S, r ≤ D d := by
    rintro r (rfl | ⟨hr, h⟩)
    · exact rate_nonneg _
    by_contra! hn
    obtain ⟨s, hs, hs'⟩ := exists_between hn
    have hs0 : 0 ≤ s := (rate_nonneg _).trans hs.le
    suffices Achievable (block d) s from
      hs.not_ge (le_rate_of_achievable (rate_bddAbove (block_converse hd)) this)
    have hg : Tendsto (fun n : ℕ => (r - s) * (n:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hs')
    refine ⟨hs0, fun δ hδ => ?_⟩
    filter_upwards [hg.eventually (eventually_ge_atTop 1), h (δ/2) (by positivity)] with n h1 h2
    refine ⟨⌊r * n⌋₊, ?_, elim_ok n _ δ hδ h2⟩
    linarith only [h1, Nat.sub_one_lt_floor (r * n)]
  apply le_antisymm (csSup_le ⟨0,Set.mem_insert _ _⟩ uf)
  have hb : BddAbove S := ⟨D d, uf⟩
  apply csSup_le (s := insert 0 {r | Achievable (block d) r}) ⟨0,Set.mem_insert _ _⟩
  rintro r (rfl | ⟨hr, h⟩)
  · exact le_csSup hb (Set.mem_insert _ _)
  apply le_csSup hb
  refine Set.mem_insert_of_mem _ ⟨hr, fun δ hδ => ?_⟩
  filter_upwards [h ((δ / 2)^2) (by positivity)] with n hn
  obtain ⟨k, hk, hblock⟩ := hn
  have hl : ⌊r * n⌋₊ ≤ k := by
    exact_mod_cast (Nat.floor_le (show 0 ≤ r * (n:ℝ) by positivity)).trans hk
  have ht := (block_truncate hd hblock hl).to_prepares hd
  rw [Real.sqrt_sq (by positivity), mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht
  exact intro_ok _ _ _ ht

theorem LOCC_eq {d : ℕ} (hd : 2 ≤ d) : LOCC d = D d := by
  apply fixed_eq hd _ (fun _ _ _ h => h)
  intro n k δ hδ h
  obtain ⟨s, hs, hle⟩ := h.to_block
  exact ⟨s, hs, (mul_le_mul_of_nonneg_left (by linarith : 1 - δ ≤ 1 - δ/2)
    (by positivity)).trans hle⟩

theorem LOCCClosure_eq {d : ℕ} (hd : 2 ≤ d) : LOCCClosure d = D d := by
  apply fixed_eq hd _ (fun _ _ _ h => h.in_closure hd)
  intro n k δ hδ h
  have hb := (h.approx (show 0 < δ/2 by positivity)).to_block
  rwa [add_halves] at hb

/-- The limit is unchanged under fixed lengths and operational distance. -/
theorem LOCC_convergence :
    Tendsto (fun d : ℕ => (d:ℝ) * LOCC d) atTop (𝓝 L) := by
  apply convergence.2.2.congr'
  filter_upwards [eventually_ge_atTop 2] with d hd
  rw [LOCC_eq hd]

end E17
