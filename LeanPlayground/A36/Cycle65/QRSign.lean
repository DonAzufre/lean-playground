module

public import LeanPlayground.A36.ThreePrime.Rescale

/-! # Quadratic signs and pairs of Fourier slices on the 65-cycle -/

@[expose] public section

namespace A36.Cycle65

open Finset IsLocalRing

/-- Quadratic character modulo 13, extended by zero. -/
def qrSign (i : ZMod 13) : ℤ := if i = 0 then 0 else if i ^ 6 = 1 then 1 else -1

theorem qrSign_mul : ∀ i j : ZMod 13, qrSign (i*j) = qrSign i * qrSign j := by
  decide +kernel

theorem qrSign_sq : ∀ i : ZMod 13, i ≠ 0 → qrSign i ^ 2 = 1 := by decide +kernel

theorem qrSign_sum : ∑ i, qrSign i = 0 := by decide +kernel

variable {K : Type*} [Field K]

/-- A five-point Fourier mode, retaining the column as a variable. -/
def mode (w : K) (B : ZMod 5 → ZMod 13 → K) (l : ZMod 5) (j : ZMod 13) :=
  ∑ r, B r j * w ^ (l.val * r.val)

/-- The five by thirteen Fourier transform in product coordinates. -/
noncomputable def freq (w u : K) (F : ZMod 5 → ZMod 13 → K) (l : ZMod 5) (i : ZMod 13) :=
  ∑ j : ZMod 13, (∑ r : ZMod 5, F r j * w ^ (l.val * r.val)) * u ^ (i.val * j.val)

/-- The two odd slices are related by convolution with the quadratic
character, up to a diagonal term that vanishes on reduction modulo 13. -/
def Relation (x y : ZMod 13 → K) : Prop :=
  (∀ i, x (-i) = -x i) ∧ (∀ i, y (-i) = -y i) ∧
  ∃ (V : ValuationSubring K) (d : V), CharP (ResidueField V) 13 ∧ residue V d = 0 ∧
    ∀ i, x i = 0 ↔ (d : K) * y i + ∑ j, (qrSign (i-j) : K) * y j = 0

end A36.Cycle65
