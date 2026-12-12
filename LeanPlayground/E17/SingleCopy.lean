module

public import LeanPlayground.E17.BellCriterion
public import LeanPlayground.E17.ProductPack
public import LeanPlayground.E17.ProductTensor

/-!
# Exact one-copy optimum for every dimension

The bound on product rows puts no restriction on a single input.
Thus the best Bell overlap under arbitrary finite two-way LOCC agrees
with the separable optimum. The operational minimum error is attained,
including when the target contains more than one Bell pair.
-/

@[expose] public noncomputable section
namespace E17
variable {d n k : ℕ} {δ s : ℝ}

/-- Optimal error for any number of input singlets. -/
theorem binary_prepares :
    prepares 2 n k δ ↔ 1 - (2:ℝ)^(min n k) / (2:ℝ)^k ≤ δ := by
  rw [prepares_iff_block (by decide : 2 ≤ 2), sub_le_comm, le_div_iff₀ (by positivity), mul_comm]
  exact ⟨fun ⟨_,h,h'⟩ => h'.trans (Box.binary_upper n k h),
    fun h => ⟨_,Box.binary_score n k,h⟩⟩

theorem SepScoreAt.single (hd : 2 ≤ d) (h : SepScoreAt d 1 k s) : s ≤ (d:ℝ)/(d-1) := by
  obtain ⟨I,O,_,_,A,B,ht,_,rfl⟩ := h
  exact ht.single hd

private theorem one_attain (hd : 2 ≤ d) (hk : 1 ≤ k) :
    Score k (copies d 1) ((d:ℝ)/(d-1)) := by
  rcases hd.eq_or_lt with rfl|hd
  · simpa only [min_eq_left hk, pow_one, Nat.cast_ofNat,
      show (2:ℝ)/(2-1) = 2 by norm_num] using Box.binary_score 1 k
  rw [← Box.binary_one hd.le hk]
  exact Box.Front.score (Box.binary_greatest hd).1

theorem single_output (hd : 2 ≤ d) (hk : 1 ≤ k) :
    IsGreatest {s | ∃ S, Run (Out k) (copies d 1) S ∧ overlap S = s} ((d:ℝ)/(d-1)) := by
  obtain ⟨S,hS,hs⟩ := (one_attain hd hk).run (Out k) (Fintype.card_fin _) (copies_state hd 1).1
  refine ⟨⟨S,hS,le_antisymm (hS.toSepScoreAt.single hd) hs⟩, ?_⟩
  rintro _ ⟨T,hT,rfl⟩
  exact hT.toSepScoreAt.single hd

theorem single_separable (hd : 2 ≤ d) (hk : 1 ≤ k) :
    IsGreatest {s | SepScoreAt d 1 k s} ((d:ℝ)/(d-1)) := by
  obtain ⟨S,hS,hs⟩ := (single_output hd hk).1
  exact ⟨hs ▸ hS.toSepScoreAt, fun _ h => SepScoreAt.single hd h⟩

/-- The optimal trace distance to k Bell pairs from one input copy. -/
theorem single_prepares (hd : 2 ≤ d) (hk : 1 ≤ k) :
    prepares d 1 k δ ↔ 1 - (d:ℝ)/(d-1) / (2:ℝ)^k ≤ δ := by
  rw [sub_le_comm, le_div_iff₀ (by positivity), mul_comm]
  constructor
  · rintro ⟨S,hr,h⟩
    have he := h.bell_error
    simp only [Out, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at he
    rw [mul_comm]
    exact ((le_div_iff₀ (by positivity)).mp (sub_le_comm.mp he)).trans (hr.toSepScoreAt.single hd)
  exact fun h => (prepares_iff_block hd).mpr ⟨_,one_attain hd hk,h⟩

theorem single_closure (hd : 2 ≤ d) (hk : 1 ≤ k) :
    preparesClosure d 1 k δ ↔ 1 - (d:ℝ)/(d-1) / (2:ℝ)^k ≤ δ := by
  refine ⟨fun h => le_of_forall_pos_le_add fun η hη => (single_prepares hd hk).mp (h.approx hη),
    fun h => ((single_prepares hd hk).mpr h).in_closure hd⟩

theorem qutrit_single : prepares 3 1 1 δ ↔ 1/4 ≤ δ := by
  rw [single_prepares (by decide) (by decide)]
  norm_num

end E17
