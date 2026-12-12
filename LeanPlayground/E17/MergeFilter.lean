module

public import LeanPlayground.E17.MergeBasic

/-! A diagonal filter, specified by its real amplitude on each joint symbol. -/

@[expose] public noncomputable section
namespace E17.Merge
open Matrix
open scoped ComplexOrder

def filtered {H : Type} (R : Bi H) (v : H × H → ℝ) : Bi H :=
  Matrix.of fun x y => ((v x * v y : ℝ) : ℂ) * R x y

variable {H : Type} [Fintype H]

theorem filtered_psd {R : Bi H} (hr : R.PosSemidef) (v : H × H → ℝ) :
    (filtered R v).PosSemidef := by
  classical
  let D : Bi H := diagonal (fun x => (v x : ℂ))
  have eq : filtered R v = D * R * Dᴴ := by
    ext x y
    simp [filtered, D, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_left_comm, mul_comm]
  rw [eq]
  exact hr.mul_mul_conjTranspose_same D

theorem trace_filtered (R : Bi H) (v : H × H → ℝ) :
    (filtered R v).trace.re = ∑ i, (R i i).re * (v i)^2 := by
  simp [Matrix.trace, filtered, Complex.re_sum, sq, mul_comm]

end E17.Merge
