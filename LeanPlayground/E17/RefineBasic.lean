module

public import LeanPlayground.E17.QuadChain
public import LeanPlayground.E17.MergeLetters

/-! # Registers for iterated exchanges of qutrits -/
@[expose] public noncomputable section
namespace E17.Refine
open Matrix

abbrev Rep (m : ℕ) := Option (Fin m)
abbrev Row (m : ℕ) := Rep m → Qut
abbrev Op (H : Type) := Matrix H H ℂ

def count {m : ℕ} (x : Row m) (a : Qut) : ℕ :=
  (Finset.univ.filter fun i => x i = a).card

def orbit {m : ℕ} (x : Row m) := Finset.univ.filter fun y : Row m => count y = count x

def symProj (m : ℕ) : Op (Row m) :=
  Matrix.of fun x y => if count y = count x then ((orbit x).card : ℂ)⁻¹ else 0

def exch {m : ℕ} (i : Fin m) (x : Row m) : Row m :=
  x ∘ Equiv.swap none (some i)

def layer {m : ℕ} (i : Fin m) : Op (Row m) :=
  Matrix.of fun x y => (if x = y then 9999/10000 else 0) +
    (if exch i x = y then 1/10000 else 0)

def mixer (m : ℕ) : Op (Row m) := ((List.finRange m).map layer).prod

def ampl {ι : Type} (A : Op (ι → Qut)) :
    (n : ℕ) → Op (ι → word 3 n)
  | 0 => Matrix.of fun _ _ => 1
  | n+1 => Matrix.of fun x y => A (fun i => (x i).1) (fun i => (y i).1) *
      ampl A n (fun i => (x i).2) (fun i => (y i).2)

def repVec {ι H : Type} [Fintype ι] (v : H → ℂ) (x : ι → H) : ℂ := ∏ i, v (x i)

def pure {n : ℕ} (u : Fin n → Qut → ℂ) (x : word 3 n) : ℂ :=
  ∏ i, u i (Merge.letters x i)

def small {n : ℕ} (v : word 3 n → ℂ) : Prop :=
  ∀ u : Fin n → Qut → ℂ, (∀ i, sqLen (u i) = 1) →
    ‖star (pure u) ⬝ᵥ v‖^2 ≤ (17/18:ℝ)^n * sqLen v

def pairOp : Op (Bool → Qut) :=
  Matrix.of fun x y => (if x = y then 9999/10000 else 0) +
    (if (fun i => x (!i)) = y then 1/10000 else 0)

def test {ι : Type} [Fintype ι] [DecidableEq ι] (A : Op (ι → Qut)) {n : ℕ} (v : word 3 n → ℂ) : ℝ :=
  (star (repVec v) ⬝ᵥ (ampl A n *ᵥ repVec v)).re

end E17.Refine
