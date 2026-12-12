module

public import LeanPlayground.E17.DoubleCost
public import Mathlib.Topology.Instances.Matrix

/-!
# Compactness for two normalised local filters

Normalising each filter fixes its Hilbert–Schmidt energy. The resulting
set is closed and its entries lie in the closed unit disk. Both the Bell
gain and the complementary loss vary continuously on the product.
-/
@[expose] public noncomputable section
namespace E17.Double
open Matrix

private theorem energy_sum {d : ℕ} (A : FilterMat d) : hs2 A = ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [hs2, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem compact_unit (d : ℕ) : IsCompact {A : FilterMat d | hs2 A = 1} := by
  have h : Continuous (fun A : FilterMat d => hs2 A) := by
    have hi : Continuous (fun A : FilterMat d => A) := continuous_id
    exact Complex.continuous_re.comp (hi.matrix_conjTranspose.matrix_mul hi).matrix_trace
  apply (isCompact_closedBall (0:ℂ) 1).matrix.of_isClosed_subset
    (isClosed_eq h continuous_const)
  intro A hA
  change hs2 A = 1 at hA
  rw [energy_sum] at hA
  apply Set.mem_matrix.mpr
  intro i j
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _)]
  calc
    ‖A i j‖^2 ≤ ∑ k, ‖A i k‖^2 :=
      Finset.single_le_sum (f := fun k => ‖A i k‖^2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ h, ∑ k, ‖A h k‖^2 :=
      Finset.single_le_sum (f := fun h => ∑ k, ‖A h k‖^2)
        (fun h _ => Finset.sum_nonneg fun k _ => sq_nonneg _) (Finset.mem_univ i)
    _ = 1 := hA

private theorem continuous_act (d : ℕ) :
    Continuous (fun x : FilterMat d × FilterMat d => act x.1 x.2 (copies d 2)) := by
  have hk : Continuous (fun x : FilterMat d × FilterMat d => Matrix.kronecker x.1 x.2) := by
    apply continuous_matrix
    intro i j
    exact (continuous_fst.matrix_elem i.1 j.1).mul (continuous_snd.matrix_elem i.2 j.2)
  exact (hk.matrix_mul (continuous_const (y := copies d 2))).matrix_mul hk.matrix_conjTranspose

theorem continuous_gain (d : ℕ) :
    Continuous (fun x : FilterMat d × FilterMat d => gain x.1 x.2) := by
  unfold gain overlap
  exact Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (continuous_act d).matrix_elem (i,i) (j,j))

theorem continuous_loss (d : ℕ) :
    Continuous (fun x : FilterMat d × FilterMat d => loss x.1 x.2) :=
  ((Complex.continuous_re.comp (continuous_act d).matrix_trace).mul continuous_const).sub
    (continuous_gain d)

end E17.Double
