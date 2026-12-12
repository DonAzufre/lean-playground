module

public import LeanPlayground.E17.Forms

/-!
# A bound at the leaves of an adaptive protocol

The first trace follows the input probability. A second, independent trace
follows the identity operator through the same operations. This avoids any
bound on the number of leaves or communication rounds.
-/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped Kronecker ComplexOrder

variable {H J K : Type} [Fintype H] [Fintype J] [Fintype K]

omit [Fintype K] in
theorem act_act (A B : Matrix J H ℂ) (U V : Matrix K J ℂ) (R : Bi H) :
    act U V (act A B R) = act (U * A) (V * B) R := by
  simp only [act, Matrix.kronecker, mul_kronecker_mul, conjTranspose_mul, Matrix.mul_assoc]

theorem trace_act_one [DecidableEq H] (A B : Matrix J H ℂ) :
    (act A B 1).trace.re = hs2 A * hs2 B := by
  have h : ((Aᴴ * A).trace).im = 0 := by
    exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).trace_nonneg).2.symm
  rw [act, Matrix.mul_one, trace_mul_comm, Matrix.kronecker, conjTranspose_kronecker,
    ← mul_kronecker_mul, Matrix.trace_kronecker, Complex.mul_re, h, zero_mul, sub_zero]
  rfl

variable [DecidableEq H] [DecidableEq J]

omit [DecidableEq H] [DecidableEq J] in
private theorem post_trace (A B : Matrix J H ℂ) {R : Bi H} (hr : R.PosSemidef) :
    0 ≤ (act A B R).trace.re :=
  (Complex.nonneg_iff.mp (hr.mul_mul_conjTranspose_same (Matrix.kronecker A B)).trace_nonneg).1

theorem Score.two_traces {a b s : ℝ} {k : ℕ} {R : Bi H}
    (hr : R.PosSemidef) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : ∀ {O : Type} [Fintype O] [DecidableEq O] (A B : Matrix O H ℂ),
      Fintype.card O = 2 ^ k →
      overlap (act A B R) ≤ a * (act A B R).trace.re + b * (act A B 1).trace.re)
    (hs : Score k R s) :
    s ≤ a * R.trace.re + b * (1 : Bi H).trace.re := by
  suffices ∀ {J : Type} [Fintype J] [DecidableEq J] {T : Bi J} {u : ℝ},
      Score k T u → ∀ A B : Matrix J H ℂ, T = act A B R →
      u ≤ a * (act A B R).trace.re + b * (act A B 1).trace.re by
    simpa [act, Matrix.kronecker] using this hs 1 1 (by simp [act, Matrix.kronecker])
  intro J _ _ T u h
  induction h with
  | done T size =>
    intro A B ht
    rw [ht]
    exact hl A B size
  | giveUp =>
    intro A B _
    exact add_nonneg (mul_nonneg ha (post_trace A B hr))
      (mul_nonneg hb (post_trace A B Matrix.PosSemidef.one))
  | @round J K I L _ _ _ _ _ _ T U V f hu hv _ ih =>
    intro A B ht
    have sub (i : I) (j : L) := ih i j (U i * A) (V i j * B) (by rw [ht, act_act])
    rw [← sum_trace_act hu hv (act A B R), ← sum_trace_act hu hv (act A B 1)]
    simp only [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, act_act]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => sub i j

end E17
