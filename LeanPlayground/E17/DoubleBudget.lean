module

public import LeanPlayground.E17.DoubleLeaf
public import LeanPlayground.E17.DoubleCompact
public import LeanPlayground.E17.DoubleScale
public import Mathlib.Topology.Order.Compact

/-!
# A uniform penalty for imperfect two-copy branches

The rank argument controls a single filter at loss zero. On the compact
set of normalized filters whose gain exceeds a slightly larger threshold,
loss has a positive minimum. Homogeneity then gives an affine estimate
that can be summed over arbitrarily many outcomes.
-/

@[expose] public noncomputable section
namespace E17.Double

private theorem penalize {X : Type} [TopologicalSpace X] {S : Set X} (hs : IsCompact S)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (hn : ∀ x, 0 ≤ g x)
    {c : ℝ} (hz : ∀ x ∈ S, g x = 0 → f x < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, f x ≤ c + C * g x := by
  let T := S ∩ {x | c ≤ f x}
  have ht : IsCompact T := hs.inter_right (isClosed_le continuous_const hf)
  by_cases he : T.Nonempty
  · obtain ⟨a,ha,ha'⟩ := ht.exists_isMinOn he hg.continuousOn
    obtain ⟨b,hb,hb'⟩ := ht.exists_isMaxOn he hf.continuousOn
    have hpos : 0 < g a := (hn a).lt_of_ne fun h => (hz a ha.1 h.symm).not_ge ha.2
    let C := (f b - c)/g a
    have hc : 0 ≤ C := div_nonneg (sub_nonneg.mpr hb.2) hpos.le
    refine ⟨C,hc,fun x hx => ?_⟩
    rcases le_total c (f x) with h|h
    · have hxt : x ∈ T := ⟨hx,h⟩
      have hx' : f x ≤ f b := hb' hxt
      have heq : C * g a = f b - c := div_mul_cancel₀ _ hpos.ne'
      linarith only [hx', heq, mul_le_mul_of_nonneg_left (show g a ≤ g x from ha' hxt) hc]
    · exact h.trans (le_add_of_nonneg_right (mul_nonneg hc (hn x)))
  refine ⟨0,le_rfl,fun x hx => ?_⟩
  rw [zero_mul, add_zero]
  exact le_of_not_ge fun h => he ⟨x,hx,h⟩

variable {d : ℕ}

theorem budget (hd : 2 ≤ d) {c : ℝ} (hc : (volume d 2)⁻¹ < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A B : FilterMat d,
      gain A B ≤ c * (hs2 A * hs2 B) + C * loss A B := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hv : 0 < volume d 2 := pow_pos (mul_pos (by linarith) (by linarith)) _
  have hz : ∀ x ∈ {A : FilterMat d | hs2 A = 1} ×ˢ {A : FilterMat d | hs2 A = 1},
      loss x.1 x.2 = 0 → gain x.1 x.2 < c := by
    rintro ⟨A,B⟩ ⟨ha,hb⟩ h
    have hu := leaf hd A B (sub_eq_zero.mp h)
    rw [show hs2 A = 1 from ha, show hs2 B = 1 from hb, mul_one] at hu
    apply lt_of_le_of_lt _ hc
    rw [← one_div, le_div_iff₀ hv, mul_comm]
    exact hu
  obtain ⟨C,hC,h⟩ := penalize ((compact_unit d).prod (compact_unit d))
    (continuous_gain d) (continuous_loss d) (fun _ => loss_nonneg hd _ _) hz
  exact ⟨C,hC,scale_bound (fun A B ha hb => h (A,B) ⟨ha,hb⟩)⟩

end E17.Double
