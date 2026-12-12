module

public import LeanPlayground.E17.BoxFilter
public import LeanPlayground.E17.BoxBasic

/-! # Capping the score of a filtered block using a longer input -/

@[expose] public noncomputable section
namespace E17.Box
open scoped ComplexOrder

/-- If m copies cannot reach the requested fidelity, every shorter
block inherits the same cap by discarding extra copies. For longer
blocks the probability of passing the Bell test is at most one. -/
theorem cap {c j k m : ℕ} (hc : 2 ≤ c) {ε : ℝ} (h : ¬block c m k ε) :
    Bound k (copies c j) (fun _ => True)
      ((2:ℝ)^k * (1 - ε * (if j ≤ m then 1 else 0))) := by
  intro J L _ _ _ A B _ hb s hs
  rw [word_card, Nat.cast_pow]
  refine filter_bound hc ?_ A B hb s hs
  intro t ht
  split
  · rename_i hj
    rw [mul_one]
    apply le_of_not_ge
    intro hle
    apply h
    refine ⟨t, ?_, hle⟩
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [Nat.add_comm, Weak.score_split]
    have hv := copies_state hc b
    simpa only [hv.2, Complex.one_re, one_mul] using ht.discard _ hv.1.isHermitian
  · have hv := copies_state hc j
    obtain ⟨S, hS, hle⟩ := ht.run (Out k) (Fintype.card_fin _) hv.1
    simpa only [hS.trace_eq, hv.2, Complex.one_re, Out, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, mul_zero, sub_zero, mul_one] using
      hle.trans (overlap_bounds (hS.psd hv.1)).2

end E17.Box
