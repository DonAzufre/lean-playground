module

public import LeanPlayground.E17.BoxRun
public import LeanPlayground.E17.DistanceRate

/-!
# Fixed output length for the box-restricted first round

Truncating the continuation on every branch preserves the original
instrument and its column restrictions. Consequently the fixed-length
operational rate agrees with the rate defined by Bell scores.
-/

@[expose] public noncomputable section
namespace E17.Box

open Matrix Filter
open scoped Topology ComplexOrder

variable {d c n k l : ℕ} {s δ : ℝ}

/-- Only the continuations change when surplus Bell pairs are discarded. -/
theorem Front.truncate (h : Front d c n k s) (hd : 2 ≤ d) (hl : l ≤ k) :
    ∃ t, Front d c n l t ∧ s ≤ (2:ℝ)^(k-l) * t := by
  obtain ⟨J,I,L,_,_,_,_,A,B,t,ha,hb,hbox,ht,rfl⟩ := h
  have hp := (copies_state hd n).1
  choose u hu he using fun i j => (ht i j).truncate
    (hp.mul_mul_conjTranspose_same (Matrix.kronecker (A i) (B i j))) hl
  refine ⟨∑ i, ∑ j, u i j,
    ⟨J,I,L,inferInstance,inferInstance,inferInstance,inferInstance,A,B,u,ha,hb,hbox,hu,rfl⟩, ?_⟩
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j

theorem frontBlock.truncate (h : frontBlock d c n k δ) (hd : 2 ≤ d) (hl : l ≤ k) :
    frontBlock d c n l δ := by
  obtain ⟨s,hs,hle⟩ := h
  obtain ⟨t,ht,hst⟩ := hs.truncate hd hl
  refine ⟨t,ht,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^(k-l) by positivity)
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hl]
  exact hle.trans hst

private theorem bounded (hd : 2 ≤ d) :
    BddAbove (insert 0 {r | Achievable (frontBlock d c) r}) := by
  apply rate_bddAbove (d := d)
  rintro n k ε ⟨s,hs,hle⟩
  exact block_converse hd n k ε ⟨s,hs.score,hle⟩

/-- Fixing the target at exactly floor(r n) Bell pairs and measuring
error by all binary tests gives the same supremum as the score criterion. -/
theorem fixedRate_eq (hd : 2 ≤ d) :
    fixedRate (frontPrepares d c) = rate (frontBlock d c) := by
  let S := insert (0:ℝ) {r : ℝ | 0 ≤ r ∧ ∀ δ : ℝ, 0 < δ →
    ∀ᶠ n : ℕ in atTop, frontPrepares d c n ⌊r*n⌋₊ δ}
  have hu : ∀ r ∈ S, r ≤ rate (frontBlock d c) := by
    rintro r (rfl | ⟨hr,h⟩)
    · exact rate_nonneg _
    by_contra! hn
    obtain ⟨s,hs,hs'⟩ := exists_between hn
    have hg : Tendsto (fun n : ℕ => (r-s) * (n:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hs')
    apply hs.not_ge
    apply le_rate_of_achievable (bounded hd)
    refine ⟨(rate_nonneg _).trans hs.le, fun δ hδ => ?_⟩
    filter_upwards [hg.eventually (eventually_ge_atTop 1), h δ hδ] with n h₁ h₂
    refine ⟨⌊r*n⌋₊, ?_, h₂.to_block⟩
    linarith only [h₁, Nat.sub_one_lt_floor (r*n)]
  apply le_antisymm (csSup_le ⟨0,Set.mem_insert _ _⟩ hu)
  have hb : BddAbove S := ⟨_,hu⟩
  apply csSup_le (s := insert 0 {r | Achievable (frontBlock d c) r}) ⟨0,Set.mem_insert _ _⟩
  rintro r (rfl | ⟨hr,h⟩)
  · exact le_csSup hb (Set.mem_insert _ _)
  apply le_csSup hb
  refine Set.mem_insert_of_mem _ ⟨hr, fun δ hδ => ?_⟩
  filter_upwards [h ((δ/2)^2) (by positivity)] with n hn
  obtain ⟨k,hk,hblock⟩ := hn
  have hl : ⌊r*n⌋₊ ≤ k := by
    exact_mod_cast (Nat.floor_le (show 0 ≤ r * (n:ℝ) by positivity)).trans hk
  have ht := (hblock.truncate hd hl).to_prepares hd
  rwa [Real.sqrt_sq (by positivity), mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht

end E17.Box
