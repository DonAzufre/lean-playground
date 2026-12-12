module

public import LeanPlayground.A36.Cycle65.Bridge
public import LeanPlayground.A36.Cycle65.NonQR
public import LeanPlayground.A36.Cycle65.Quadratic
public import LeanPlayground.A36.Cycle65.Paired

/-! # Every spectral phase at a uniform time on the 65-cycle is algebraic -/

@[expose] public section

namespace A36.Cycle65
open FiveRows

/-- Sorting the two pairs of widths replaces the fifth root by its square
in one branch. Restore the original order before joining the two ends. -/
theorem reduced_shape : ReducedShape := by
  intro L _ _ w hw B hpos hsym hr hc hsum
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  obtain ⟨v, a, b, c, hv, hvw, hodd, ht, hbc, hmax, hA⟩ :=
    FiveRows.sort (by decide) w hw B hsym hsum
  obtain ⟨hp, cases⟩ := bridge v hv B hpos hsym hr hc a b c hodd ht hbc hmax hA
  have h := all_odd v hv B a b c hA hsym hr hc hbc hodd ht hp cases
  have h1 : width (mode v B 1) = b := (hA 1).symm
  have h2 : width (mode v B 2) = c := (hA 2).symm
  refine ⟨quadratic v hv B hsym b c h1 h2 hbc (by omega) hp h, ?_⟩
  obtain ⟨h0, ho1, ho2, hw1, -, -⟩ := h
  obtain ⟨hb', hc'⟩ := odd_widths v hv B hsym hr hc a b c hbc hA h0 ho1 ho2 hw1
  rcases hvw with rfl | rfl
  · exact Or.inl ⟨hb'.trans h1.ge, hc'.trans h2.ge⟩
  · rw [double_mode w hw, mul_one] at h1
    rw [double_mode w hw, show (2 * 2 : ZMod 5) = -1 by decide] at h2
    exact Or.inr ⟨hb'.trans h1.ge, hc'.trans h2.ge⟩

theorem algebraic (t : ℝ) (hu : Uniform (phase (n := 65) t)) (i : ZMod 65) :
    IsAlgebraic ℚ (phase t i) :=
  paired_algebraic reduced_shape t hu i

end A36.Cycle65
