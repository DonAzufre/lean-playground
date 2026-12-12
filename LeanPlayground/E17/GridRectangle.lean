module

public import LeanPlayground.E17.GridLeaf
public import LeanPlayground.E17.PureCriterion

/-!
# Pure two-copy inputs on a grid rectangle

A column of the density matrix gives the alternating sum over the two
orientations of each edge, with a common factor of one over 36.
-/

@[expose] public noncomputable section
namespace E17.Grid
open Matrix

def rectangle (i j a b : Fin 3) : Matrix Site Site ℂ :=
  Matrix.single (site (i,a)) (site (j,b)) 1 -
  Matrix.single (site (j,a)) (site (i,b)) 1 -
  Matrix.single (site (i,b)) (site (j,a)) 1 +
  Matrix.single (site (j,b)) (site (i,a)) 1

private theorem eq_site (i a : Fin 3) (x : Site) :
    site (i,a) = x ↔ i = x.1 ∧ a = x.2.1 := by
  obtain ⟨k,c,⟨⟩⟩ := x
  change (i,a,()) = (k,c,()) ↔ _
  simp

private theorem entry (i a j b : Fin 3) (x y : Site) :
    (if site (i,a) = x ∧ site (j,b) = y then (1 : ℂ) else 0) =
      (if x.1 = i ∧ y.1 = j then 1 else 0) *
      (if x.2.1 = a ∧ y.2.1 = b then 1 else 0) := by
  rw [mul_ite, mul_one, mul_zero, ← ite_and]
  simp only [eq_site]
  simp only [eq_comm, and_assoc, and_left_comm, and_comm]

theorem rectangle_supported (i j a b : Fin 3) :
    supported (copies 3 2) (rectangle i j a b) := by
  refine ⟨Matrix.single (site (i,a)) (site (j,b)) 36, ?_⟩
  ext x y
  simp only [applyOp, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.single_apply,
    Fintype.sum_prod_type, mul_ite, mul_zero, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

  simp only [rectangle, Matrix.add_apply, Matrix.sub_apply, Matrix.single_apply]
  simp only [entry]
  change _ = rho 3 (x.1,y.1) (i,j) *
    (rho 3 (x.2.1,y.2.1) (a,b) * trivialPair ((),()) ((),())) * 36
  conv_rhs => norm_num [rho, wedge, trivialPair]
  ring

end E17.Grid
