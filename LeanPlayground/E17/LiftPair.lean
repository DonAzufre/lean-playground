module

public import LeanPlayground.E17.LiftDefs
public import LeanPlayground.E17.Blocks
public import LeanPlayground.E17.Deletion

/-!
# Reading a retained subspace on one site

When both symbols avoid the announced coordinate, deletion gives the
antisymmetric state of dimension one less. If Alice's symbol is the
announced coordinate she writes zero and Bob is maximally mixed.
-/

@[expose] public noncomputable section
namespace E17.Weak.Lift
open Matrix

variable {d : ℕ}

def part (j : Fin (d+1)) (b : Bool) : Bi (Fin (d+1)) :=
  Matrix.of fun x y =>
    if j ≠ x.2 ∧ j ≠ y.2 ∧ decide (j = x.1) = b ∧ decide (j = y.1) = b
      then (((d : ℝ) + 1) / mult d b) • rho (d+1) x y else 0

def chooseA (j : Fin (d+1)) (b : Bool) : Matrix (Fin d) (Fin (d+1)) ℂ :=
  bob j (!b)

theorem choose_complete (hd : 2 ≤ d) (j : Fin (d+1)) : Complete (chooseA j) := by
  have h := bob_complete hd j
  rw [Fintype.sum_bool] at h
  rw [Complete, Fintype.sum_bool, add_comm (_ * _)]
  exact h

def waste (d : ℕ) : Bi (Fin d) :=
  Matrix.of fun x y =>
    if x.1.val = 0 ∧ y.1.val = 0 ∧ x.2 = y.2 then 1 / (d : ℂ) else 0

theorem waste_trace (hd : 2 ≤ d) : (waste d).trace = 1 := by
  let z : Fin d := ⟨0, by omega⟩
  have he (t : Fin d) : t.val = 0 ↔ t = z := by
    change t.val = z.val ↔ t = z
    rw [Fin.ext_iff]
  have h : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [Matrix.trace, Fintype.sum_prod_type, waste, he]
  rw [Finset.sum_comm]
  simp [nsmul_eq_mul, h]

theorem waste_hermitian (_hd : 2 ≤ d) : (waste d).IsHermitian := by
  ext x y
  simp [waste, Matrix.conjTranspose_apply, and_left_comm, eq_comm]
  split <;> simp

theorem part_ne (j : Fin (d+1)) (b : Bool) (x y : Fin (d+1) × Fin (d+1))
    (h : part j b x y ≠ 0) :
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

private def point (j : Fin (d+1)) (a : Bool) (i : Fin d) : Fin (d+1) :=
  if a then j else j.succAbove i

private def gate (a : Bool) (i : Fin d) : ℂ :=
  if a then (if i.val = 0 then 1 else 0) else 1

private lemma chooseA_apply (j : Fin (d+1)) (a : Bool) (i : Fin d) (x : Fin (d+1)) :
    chooseA j a i x = if point j a i = x then gate a i else 0 := by
  cases a <;> by_cases h : i.val = 0 <;> simp [chooseA, bob, point, gate, h]

private lemma choose_entry (j : Fin (d+1)) (a c : Bool) (R : Bi (Fin (d+1))) (x y z t : Fin d) :
    act (chooseA j a) (chooseA j c) R (x,y) (z,t) =
      (gate a x * gate c y) * R (point j a x, point j c y) (point j a z, point j c t) *
      star (gate a z * gate c t) := by
  simp [act, Matrix.mul_apply, Matrix.kronecker, Fintype.sum_prod_type, chooseA_apply,
    ite_mul, mul_ite, apply_ite (star : ℂ → ℂ)]

theorem choose_action (hd : 2 ≤ d) (j : Fin (d+1)) (a c b : Bool) :
    act (chooseA j a) (chooseA j c) (part j b) =
      if a = b ∧ c = false then (if b then waste d else rho d) else 0 := by
  have h : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h' : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))
  have h'' : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (show d+1 ≠ 0 by omega)
  ext ⟨x,y⟩ ⟨z,t⟩
  rw [choose_entry]
  cases a <;> cases c <;> cases b <;>
    simp [part, mult, gate, point, waste, rho, wedge, Fin.ne_succAbove,
      Fin.succAbove_ne, Complex.real_smul]
  · field_simp
  · by_cases hx : x.val = 0 <;> by_cases hz : z.val = 0 <;> by_cases hy : y = t <;>
      simp [hx, hz, hy]
    field_simp

end E17.Weak.Lift
