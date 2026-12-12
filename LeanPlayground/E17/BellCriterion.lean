module

public import LeanPlayground.E17.BellExact
public import LeanPlayground.E17.BellTwirlRun
public import LeanPlayground.E17.BoxBinaryOpt

/-!
# Exact operational meaning of finite scores

For a fixed target and a fixed number of inputs there is no loss when
turning the Bell score into an error bound against every binary test.
The last twirl also preserves a restriction on the first instrument.
-/

@[expose] public noncomputable section
namespace E17

variable {d c n k : ℕ} {δ : ℝ}

theorem Run.twirl_close {S : Bi (Out k)} (h : Run (Out k) (copies d n) S) (hd : 2 ≤ d)
    (hs : (2:ℝ)^k * (1-δ) ≤ overlap S) :
    testClose (bellTwirl S) (bellProj (Out k)) δ := by
  obtain ⟨hp,ht⟩ := copies_state hd n
  apply (bellTwirl_close_iff (h.psd hp) (h.trace_eq.trans ht) (h.twirl.psd hp)
    (h.twirl.trace_eq.trans ht)).mpr
  rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < (2:ℝ)^k)] at hs
  linarith only [hs]

theorem prepares_iff_block (hd : 2 ≤ d) : prepares d n k δ ↔ block d n k δ := by
  refine ⟨prepares.to_block, ?_⟩
  rintro ⟨s,hs,h⟩
  obtain ⟨S,hS,h'⟩ := hs.run (Out k) (Fintype.card_fin _) (copies_state hd n).1
  exact ⟨_,hS.twirl,hS.twirl_close hd (h.trans h')⟩

namespace Box

theorem frontPrepares_iff (hd : 2 ≤ d) :
    frontPrepares d c n k δ ↔ frontBlock d c n k δ := by
  refine ⟨frontPrepares.to_block, ?_⟩
  rintro ⟨s,hs,h⟩
  obtain ⟨S,hS,h'⟩ := hs.run hd
  exact ⟨_,hS.twirl,hS.run.twirl_close hd (h.trans h')⟩

theorem binary_error (hd : 2 < d) :
    frontPrepares d 2 n k δ ↔ 1 - binaryValue d n k / (2:ℝ)^k ≤ δ := by
  rw [frontPrepares_iff hd.le, binary_iff hd, mul_comm, ← le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith only [h]

end Box
end E17
