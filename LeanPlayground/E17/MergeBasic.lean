module

public import LeanPlayground.E17.Signs
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! Real vector estimates for coherent transmission with side information. -/
@[expose] public noncomputable section
namespace E17.Merge
open Matrix

def energy {H : Type} [Fintype H] (x : H → ℝ) : ℝ := ∑ i, (x i)^2

theorem energy_nonneg {H : Type} [Fintype H] (x : H → ℝ) : 0 ≤ energy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def mass {H J : Type} [Fintype H] [Fintype J] (M : Matrix H J ℝ) : ℝ :=
  ∑ i, ∑ j, (M i j)^2

def Contractive {H J : Type} [Fintype H] [Fintype J] (W : Matrix H J ℝ) : Prop :=
  ∀ v, energy (W *ᵥ v) ≤ energy v

abbrev Signs (K H : Type) := K × H → Bool

def sketch {K H : Type} [Fintype K] (s : Signs K H) : Matrix K H ℝ :=
  Matrix.of fun k i => Weak.sgn (s (k,i)) / Real.sqrt (Fintype.card K : ℝ)

end E17.Merge
