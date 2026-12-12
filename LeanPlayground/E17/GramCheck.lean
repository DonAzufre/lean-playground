module

public import LeanPlayground.E17.QuadInt

/-!
# Integer Gram certificates on finite index sets

A certificate groups the basis words into disjoint blocks. Within
each block it gives integer row vectors and natural weights, with a
positive common denominator. A single entrywise check suffices. The
proof of positivity uses a sum of weighted rank-one matrices.
-/

@[expose] public noncomputable section

namespace E17.GramCheck

open Matrix
open scoped ComplexOrder

/-- Weighted inner product, padding shorter rows with zeros. -/
def dot : List ℕ → List ℤ → List ℤ → ℤ
  | [], _, _ => 0
  | w :: ws, a, b => (w:ℤ) * a.headD 0 * b.headD 0 + dot ws a.tail b.tail

variable {H : Type}

def asMatrix (A : H → H → ℤ) : Matrix H H ℂ :=
  Matrix.of fun i j => (A i j : ℂ)

private def piece (k : H → ℕ) (b : ℕ) (w : List ℕ)
    (V : H → List ℤ) : Matrix H H ℂ :=
  asMatrix fun i j => if k i = b ∧ k j = b then dot w (V i) (V j) else 0

private theorem piece_psd (k : H → ℕ) (b : ℕ) (w : List ℕ)
    (V : H → List ℤ) : (piece k b w V).PosSemidef := by
  induction w generalizing V with
  | nil =>
    have h : piece k b [] V = 0 := by
      ext i j
      simp [piece, asMatrix, dot]
    rw [h]
    exact PosSemidef.zero
  | cons a w ih =>
    let u (i : H) : ℂ := if k i = b then ((V i).headD 0 : ℤ) else 0
    have he : piece k b (a :: w) V = (a : ℝ) • vecMulVec u (star u) +
        piece k b w (fun i => (V i).tail) := by
      ext i j
      by_cases hi : k i = b <;> by_cases hj : k j = b <;>
        simp [piece, asMatrix, dot, u, vecMulVec, hi, hj, Complex.real_smul, mul_assoc]
    rw [he]
    exact ((Matrix.posSemidef_vecMulVec_self_star u).smul
      (Nat.cast_nonneg a : (0 : ℝ) ≤ a)).add (ih _)

/-- A certificate may use a different positive scale in every block. -/
theorem psd_general [Fintype H] (A : H → H → ℤ) (d : ℕ → ℕ) (k : H → ℕ) (W : ℕ → List ℕ)
    (V : H → List ℤ) (hd : ∀ i, 0 < d (k i))
    (h : ∀ i j, (d (k i) : ℤ) * A i j =
      if k i = k j then dot (W (k i)) (V i) (V j) else 0) : (asMatrix A).PosSemidef := by
  let S := Finset.univ.image k
  let M (b : ℕ) := (d b : ℝ)⁻¹ • piece k b (W b) V
  have he : asMatrix A = ∑ b ∈ S, M b := by
    ext i j
    rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem (k i) (Finset.mem_image_of_mem k
      (Finset.mem_univ i))]
    · have hn : (d (k i) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hd i).ne'
      simp only [M, piece, asMatrix, Matrix.of_apply, Matrix.smul_apply, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_natCast, eq_self, true_and]
      apply mul_left_cancel₀ hn
      rw [mul_inv_cancel_left₀ hn]
      simpa only [Int.cast_mul, Int.cast_natCast, eq_comm (a := k i)] using
        congrArg (Int.cast : ℤ → ℂ) (h i j)
    · intro b _ hb
      simp [M, piece, asMatrix, Ne.symm hb]
  rw [he]
  apply Matrix.posSemidef_sum
  exact fun b _ => (piece_psd k b (W b) V).smul
    (inv_nonneg.mpr (Nat.cast_nonneg _ : (0 : ℝ) ≤ d b))

/-- For a matrix known to be block diagonal, it suffices to test the rows
listed in each block. The inclusion condition guarantees that this covers
all entries whose two indices have the same key. -/
theorem psd_blocks [Fintype H] (A : H → H → ℤ) (d : ℕ → ℕ) (k : H → ℕ) (W : ℕ → List ℕ)
    (V : H → List ℤ) (rows : ℕ → List H) (hz : ∀ i j, k i ≠ k j → A i j = 0)
    (hc : ∀ i, i ∈ rows (k i)) (hd : ∀ i, 0 < d (k i))
    (h : ∀ i, (rows (k i)).all (fun j =>
      (d (k i) : ℤ) * A i j == dot (W (k i)) (V i) (V j)) = true) :
    (asMatrix A).PosSemidef := by
  apply psd_general A d k W V hd
  intro i j
  by_cases e : k i = k j
  · rw [ite_eq_left e]
    exact eq_of_beq (List.all_eq_true.mp (h i) j (by rw [e]; exact hc j))
  · rw [ite_eq_right e, hz i j e, mul_zero]

/-- The four-qutrit specialization used by the original certificates. -/
theorem psd (A : IMat) (d : ℕ → ℕ) (k : Four Qut → ℕ) (W : ℕ → List ℕ)
    (V : Four Qut → List ℤ) (hd : ∀ i, 0 < d (k i))
    (h : ∀ i j, (d (k i) : ℤ) * A i j =
      if k i = k j then dot (W (k i)) (V i) (V j) else 0) : (castQ A).PosSemidef :=
  psd_general A d k W V hd h

end E17.GramCheck
