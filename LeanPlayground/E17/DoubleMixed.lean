module

public import LeanPlayground.E17.DoubleEntry
public import LeanPlayground.E17.DoubleRank
public import LeanPlayground.E17.ZeroTest

/-!
# Vanishing diagonal entries give vanishing mixed minors

A zero diagonal entry of a positive matrix after filtering annihilates
the corresponding row against the original matrix. Contracting each of
the two antisymmetric factors subtracts its transposed contribution.
-/
@[expose] public noncomputable section
namespace E17.Double
open Matrix
open scoped ComplexOrder

variable {d : ℕ}

private theorem contract (hd : 2 ≤ d) (x y : Fin d) (f : Fin d × Fin d → ℂ) :
    (d:ℂ) * (d-1) * (∑ p, rho d p (x,y) * f p) = f (x,y) - f (y,x) := by
  have h : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h' : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))
  simp only [rho, Matrix.smul_apply, smul_eq_mul, mul_assoc _ (wedge d _ _),
    ← Finset.mul_sum, mul_inv_cancel_left₀ (mul_ne_zero h h')]
  simp only [wedge, Matrix.of_apply, Fintype.sum_prod_type, sub_mul, ite_mul, one_mul,
    zero_mul, ite_and, Finset.sum_sub_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Fintype.sum_ite_eq']

private theorem split_sum (g : word d 2 × word d 2 → ℂ) :
    ∑ z, g z = ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
      g ((p.1,q.1,()),(p.2,q.2,())) := by
  let e : (Fin d × Fin d) × (Fin d × Fin d) ≃ word d 2 × word d 2 :=
    ⟨fun z => ((z.1.1,z.2.1,()),(z.1.2,z.2.2,())),
      fun z => ((z.1.1,z.2.1),(z.1.2.1,z.2.2.1)),fun _ => rfl,fun _ => rfl⟩
  rw [← e.sum_comp g, Fintype.sum_prod_type]
  rfl

theorem mixed_zero (hd : 2 ≤ d) (A B : Matrix (Fin 2) (word d 2) ℂ) (i j : Fin 2)
    (he : act A B (copies d 2) (i,j) (i,j) = 0) :
    ∀ a b u v, Mixed (row A i) (row B j) a b u v = 0 := by
  intro a b u v
  have hz := zero_row (copies_state hd 2).1 (Matrix.kronecker A B) (i,j) he
    ((a,u,()),(b,v,()))
  let f (p q : Fin d × Fin d) := row A i p.1 q.1 * row B j p.2 q.2
  have hs : (∑ p : Fin d × Fin d, rho d p (a,b) *
      ∑ q : Fin d × Fin d, rho d q (u,v) * f p q) = 0 := by
    refine Eq.trans ?_ hz
    rw [Matrix.mul_apply, split_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    change _ = f p q * (rho d p (a,b) * (rho d q (u,v) * trivialPair ((),()) ((),())))
    simp only [trivialPair, Matrix.one_apply_eq, mul_one]
    ring
  have h₁ := contract hd a b (fun p => ∑ q, rho d q (u,v) * f p q)
  rw [hs, mul_zero] at h₁
  have h₂ := congrArg ((d:ℂ) * (d-1) * ·) h₁
  rw [mul_zero, mul_sub ((d:ℂ) * (d-1)), contract hd u v (f (a,b)), contract hd u v (f (b,a))] at h₂
  change 0 = f (a,b) (u,v) - f (a,b) (v,u) - (f (b,a) (u,v) - f (b,a) (v,u)) at h₂
  rw [h₂]
  unfold Mixed f
  ring
end E17.Double
