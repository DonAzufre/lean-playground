module

public import LeanPlayground.E17.BoxBasic

/-!
# Splitting a branch with restricted support on Alice's side

If Alice's columns vanish off an embedded alphabet, both endpoints of
a surviving skew pair may lie inside that alphabet. When the other
endpoint lies outside, only the diagonal term survives. This gives a
sum of actions on the remaining registers with no restriction on Bob.
-/

@[expose] public noncomputable section
namespace E17.Box
open Matrix
open scoped Classical

variable {d c : ℕ} {J H : Type} [Fintype H]

private def pairMat (A B : Matrix J (Fin d × H) ℂ) (x : Fin d × Fin d) :=
  Matrix.kronecker (slice x.1 A) (slice x.2 B)

private theorem sum_pairs (g : (Fin d × H) × Fin d × H → ℂ) :
    ∑ x, g x = ∑ i : Fin d × Fin d, ∑ z : H × H, g ((i.1,z.1),(i.2,z.2)) := by
  rw [← (Equiv.prodProdProdComm (Fin d) H (Fin d) H).symm.sum_comp g, Fintype.sum_prod_type]
  rfl

private theorem act_blocks (A B : Matrix J (Fin d × H) ℂ) (S : Bi (Fin d)) (R : Bi H) :
    act A B (par S R) = ∑ y, ∑ x, S x y • (pairMat A B x * R * (pairMat A B y)ᴴ) := by
  ext a b
  simp only [act, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    sum_pairs, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun t _ => ?_
  simp only [par, Matrix.of_apply, Matrix.conjTranspose_apply, pairMat, Matrix.kronecker,
    Matrix.kroneckerMap_apply, slice]
  ring

private def term (A B : Matrix J (Fin d × H) ℂ) (R : Bi H) (i j : Fin d) : Bi J :=
  act (slice i A) (slice j B) R - pairMat A B (j,i) * R * (pairMat A B (i,j))ᴴ

private theorem act_rho (A B : Matrix J (Fin d × H) ℂ) (R : Bi H) :
    act A B (par (rho d) R) =
      (((d:ℝ)*(d-1))⁻¹) • ∑ i : Fin d, ∑ j : Fin d, term A B R i j := by
  rw [act_blocks, Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [rho, Matrix.smul_apply, smul_eq_mul, wedge, Matrix.of_apply, Fintype.sum_prod_type,
    mul_sub, mul_ite, mul_one, mul_zero, sub_smul, ite_smul, zero_smul, ite_and,
    Finset.sum_sub_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq']
  ext a b
  simp only [term, act, pairMat, Matrix.sub_apply, Matrix.smul_apply, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast,
    smul_eq_mul, mul_sub]

private theorem split_sum {M : Type} [AddCommMonoid M] (f : Fin c ↪ Fin d) (g : Fin d → M) :
    ∑ x, g x = ∑ i, g (f i) + ∑ y ∈ outside f, g y := by
  have h : (Finset.univ.filter fun y => y ∈ Set.range f) = Finset.univ.image f := by
    ext y
    simp [Set.mem_range]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => y ∈ Set.range f) g,
    h, Finset.sum_image f.injective.injOn]
  rfl

private theorem term_sum (f : Fin c ↪ Fin d) (A B : Matrix J (Fin d × H) ℂ)
    (ha : ∀ i x y, x ∉ Set.range f → A i (x,y) = 0) (R : Bi H) :
    (∑ i, ∑ j, term A B R i j) = (∑ i, ∑ j, term (keep f A) (keep f B) R i j) +
      ∑ x : Fin c, ∑ y ∈ outside f, act (slice (f x) A) (slice y B) R := by
  have hz (x : Fin d) (hx : x ∈ outside f) : slice x A = 0 := by
    ext i y
    exact ha i x y (Finset.mem_filter.mp hx).2
  rw [split_sum f, Finset.sum_eq_zero (s := outside f), add_zero, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [split_sum f]
    congr 1
    refine Finset.sum_congr rfl fun y hy => ?_
    simp [term, pairMat, hz y hy]
  · intro x hx
    apply Finset.sum_eq_zero
    intro y _
    simp [term, act, pairMat, hz x hx]

theorem split {d c : ℕ} (hc : 2 ≤ c) (_hd : c ≤ d) {J H : Type} [Fintype H]
    (f : Fin c ↪ Fin d)
    (A B : Matrix J (Fin d × H) ℂ)
    (ha : ∀ i x y, x ∉ Set.range f → A i (x,y) = 0) (R : Bi H) :
    act A B (par (rho d) R) =
      (((c:ℝ)*(c-1))/((d:ℝ)*(d-1))) • act (keep f A) (keep f B) (par (rho c) R) +
      (((d:ℝ)*(d-1))⁻¹) • ∑ x : Fin c, ∑ y ∈ outside f, act (slice (f x) A) (slice y B) R := by
  have hc' : 2 ≤ (c:ℝ) := by exact_mod_cast hc
  have hp : (c:ℝ)*(c-1) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
  rw [act_rho, act_rho, term_sum f A B ha, smul_add, smul_smul,
    div_mul_eq_mul_div, mul_inv_cancel₀ hp, one_div]

end E17.Box
