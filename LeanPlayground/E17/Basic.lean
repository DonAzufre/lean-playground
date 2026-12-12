module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section
namespace E17

abbrev Bi (H : Type) := Matrix (H × H) (H × H) ℂ

def pt {H : Type} (R : Bi H) : Bi H :=
  Matrix.of fun x y => R (x.1,y.2) (y.1,x.2)

def wedge (d : ℕ) : Bi (Fin d) :=
  Matrix.of fun u v =>
    (if u.1 = v.1 ∧ u.2 = v.2 then 1 else 0) -
    (if u.1 = v.2 ∧ u.2 = v.1 then 1 else 0)

def rho (d : ℕ) : Bi (Fin d) := ((d : ℂ) * (d - 1 : ℂ))⁻¹ • wedge d

theorem trace_wedge (d : ℕ) : (wedge d).trace = (d : ℂ) * (d - 1 : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, wedge, Matrix.of_apply]
  have equiv (a b : Fin d) : (a = b ∧ b = a) ↔ a = b := ⟨And.left, fun h => ⟨h,h.symm⟩⟩
  simp [equiv, Finset.sum_sub_distrib, nsmul_eq_mul]
  ring

theorem trace_rho {d : ℕ} (hd : 2 ≤ d) : (rho d).trace = 1 := by
  have h : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h' : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))
  rw [rho, Matrix.trace_smul, trace_wedge, smul_eq_mul, inv_mul_cancel₀ (mul_ne_zero h h')]

/-- Tensor with each party's registers grouped together. -/
def par {H J : Type} (R : Bi H) (S : Bi J) : Bi (H × J) :=
  Matrix.of fun a b => R (a.1.1, a.2.1) (b.1.1, b.2.1) * S (a.1.2, a.2.2) (b.1.2, b.2.2)

/-- The partial transpose of the unnormalised Bell effect is swap. -/
def flipOp (H : Type) [DecidableEq H] : Bi H :=
  Matrix.of fun x y => if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0

/-- Unnormalised expectation of the maximally entangled projector. -/
def overlap {H : Type} [Fintype H] (R : Bi H) : ℝ :=
  (∑ i : H, ∑ j : H, R (i,i) (j,j)).re

def act {H J : Type} [Fintype H] (A B : Matrix J H ℂ) (R : Bi H) : Bi J :=
  (Matrix.kronecker A B) * R * (Matrix.kronecker A B).conjTranspose

end E17
