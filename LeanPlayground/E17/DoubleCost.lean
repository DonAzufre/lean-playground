module

public import LeanPlayground.E17.Forms
public import LeanPlayground.E17.Sparse

/-! # Unnormalised Bell gain and loss for a pair of local filters -/

@[expose] public noncomputable section
namespace E17.Double
open scoped ComplexOrder

abbrev FilterMat (d : ℕ) := Matrix (Fin 2) (word d 2) ℂ

def gain {d : ℕ} (A B : FilterMat d) : ℝ := overlap (act A B (copies d 2))

def loss {d : ℕ} (A B : FilterMat d) : ℝ :=
  (act A B (copies d 2)).trace.re * 2 - gain A B

theorem loss_nonneg {d : ℕ} (hd : 2 ≤ d) (A B : FilterMat d) : 0 ≤ loss A B := by
  have h := (overlap_bounds ((copies_state hd 2).1.mul_mul_conjTranspose_same
    (Matrix.kronecker A B))).2
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  exact sub_nonneg.mpr (h.trans_eq (mul_comm _ _))

end E17.Double
