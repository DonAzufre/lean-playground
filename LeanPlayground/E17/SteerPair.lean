module

public import LeanPlayground.E17.SteerDefs
public import LeanPlayground.E17.Blocks
public import LeanPlayground.E17.Deletion

/-!
# Reading an announced pair on one qutrit

Bob's retained pair is the complement of `j`. When Alice also lies in that
pair the normalised branch is a singlet. Otherwise Alice writes zero in
her output register and Bob's output is maximally mixed.
-/

@[expose] public noncomputable section
namespace E17.Weak
open Matrix

def part (j : Fin 3) (b : Bool) : Bi (Fin 3) :=
  Matrix.of fun x y =>
    if j ≠ x.2 ∧ j ≠ y.2 ∧ decide (j = x.1) = b ∧ decide (j = y.1) = b
      then (3 : ℝ) • rho 3 x y else 0

def chooseA (j : Fin 3) (b : Bool) : Matrix (Fin 2) (Fin 3) ℂ :=
  bob (d := 2) j (!b)

theorem choose_complete (j : Fin 3) : Complete (chooseA j) := by
  have h := bob_complete (d := 2) (by decide) j
  rw [Fintype.sum_bool] at h
  rw [Complete, Fintype.sum_bool, add_comm]
  exact h

def waste : Bi (Fin 2) :=
  Matrix.of fun x y =>
    if x.1.val = 0 ∧ y.1.val = 0 ∧ x.2 = y.2 then 1 / 2 else 0

theorem waste_trace : waste.trace = 1 := by
  norm_num [Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two, waste]

theorem waste_hermitian : waste.IsHermitian := by
  ext x y
  simp [waste, Matrix.conjTranspose_apply, and_left_comm, eq_comm]
  split <;> simp [map_ofNat]

theorem part_ne (j : Fin 3) (b : Bool) (x y : Fin 3 × Fin 3) (h : part j b x y ≠ 0) :
    x.1 ≠ x.2 ∧ y.1 ≠ y.2 ∧ j ≠ x.2 ∧ j ≠ y.2 ∧
      decide (j = x.1) = b ∧ decide (j = y.1) = b := by
  unfold part at h
  rw [Matrix.of_apply] at h
  split at h
  · rename_i hc
    refine ⟨?_, ?_, hc⟩
    · intro e
      exact h (by simp [rho, wedge, e, and_comm])
    · intro e
      exact h (by simp [rho, wedge, e])
  · exact (h rfl).elim

private def point (j : Fin 3) (a : Bool) (i : Fin 2) : Fin 3 :=
  if a then j else j.succAbove i

private def gate (a : Bool) (i : Fin 2) : ℂ :=
  if a then (if i.val = 0 then 1 else 0) else 1

private lemma chooseA_apply (j : Fin 3) (a : Bool) (i : Fin 2) (x : Fin 3) :
    chooseA j a i x = if point j a i = x then gate a i else 0 := by
  cases a <;> by_cases h : i = 0 <;> simp [chooseA, bob, point, gate, h]

private lemma choose_entry (j : Fin 3) (a c : Bool) (R : Bi (Fin 3)) (x y z t : Fin 2) :
    act (chooseA j a) (chooseA j c) R (x,y) (z,t) =
      (gate a x * gate c y) * R (point j a x, point j c y) (point j a z, point j c t) *
      star (gate a z * gate c t) := by
  simp [act, Matrix.mul_apply, Matrix.kronecker, Fintype.sum_prod_type, chooseA_apply,
    ite_mul, mul_ite, apply_ite (star : ℂ → ℂ)]

theorem choose_action (j : Fin 3) (a c b : Bool) :
    act (chooseA j a) (chooseA j c) (part j b) =
      if a = b ∧ c = false then (if b then waste else rho 2) else 0 := by
  ext ⟨x,y⟩ ⟨z,t⟩
  rw [choose_entry]
  cases a <;> cases c <;> cases b <;>
    norm_num [part, gate, point, waste, rho, wedge, Fin.ne_succAbove,
      Fin.succAbove_ne, Complex.real_smul]
  · ring
  · by_cases hx : x = 0 <;> by_cases hz : z = 0 <;> simp [hx,hz]

end E17.Weak
