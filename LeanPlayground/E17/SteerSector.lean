module

public import LeanPlayground.E17.SteerRead

/-!
# A decomposition conditioned on the labels sent by Bob

On the support selected by Bob, the two orientations of an edge always
agree on whether Alice's symbol is in his retained pair. This is the
reason that checking for success does not destroy the singlet.
-/

@[expose] public noncomputable section
namespace E17.Weak
open Matrix

def symAt : (n : ℕ) → word 3 n → Fin n → Fin 3
  | 0, _, i => Fin.elim0 i
  | n+1, x, i => Fin.cases x.1 (fun j => symAt n x.2 j) i

private theorem split_one (j : Fin 3) (x y : Fin 3 × Fin 3)
    (hx : j ≠ x.2) (hy : j ≠ y.2) :
    rho 3 x y = (1/3:ℝ) • ∑ b, part j b x y := by
  by_cases h : x.1 = y.1
  · simp only [Fintype.sum_bool, part, Matrix.of_apply, h]
    cases decide (j = y.1) <;> simp [Complex.real_smul, hx, hy]
  by_cases e : x.1 = y.2 ∧ x.2 = y.1
  · have hj : j ≠ x.1 := e.1.symm ▸ hy
    have hj' : j ≠ y.1 := e.2 ▸ hx
    simp [part, hx, hy, hj, hj', Complex.real_smul]
  have hz : rho 3 x y = 0 := by simp [rho, wedge, h, e]
  simp [part, hz]

theorem split_parts (n : ℕ) (g : Guess n) (x y : word 3 n × word 3 n)
    (hx : ∀ i, (g i).1 ≠ symAt n x.2 i) (hy : ∀ i, (g i).1 ≠ symAt n y.2 i) :
    copies 3 n x y = (1/3:ℝ)^n • ∑ b, parts n g b x y := by
  induction n with
  | zero =>
    change trivialPair x y = (1/3:ℝ)^0 • ∑ _ : Hit 0, trivialPair x y
    simp
  | succ n ih =>
    let g' (i : Fin n) := g i.succ
    let x' : word 3 n × word 3 n := (x.1.2,x.2.2)
    let y' : word 3 n × word 3 n := (y.1.2,y.2.2)
    let X := (x.1.1,x.2.1)
    let Y := (y.1.1,y.2.1)
    have h := split_one (g 0).1 X Y (hx 0) (hy 0)
    have ht := ih g' x' y' (fun i => hx i.succ) (fun i => hy i.succ)
    rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => Bool)), Fintype.sum_prod_type]
    change rho 3 X Y * copies 3 n x' y' = (1/3:ℝ)^(n+1) • ∑ a : Bool, ∑ b : Hit n,
      part (g 0).1 a X Y * parts n g' b x' y'
    rw [h, ht, pow_succ', smul_mul_assoc, mul_smul_comm, smul_smul, Finset.sum_mul]
    simp only [Finset.mul_sum]

theorem parts_ne (n : ℕ) (g : Guess n) (b : Hit n) (x y : word 3 n × word 3 n)
    (h : parts n g b x y ≠ 0) (i : Fin n) :
    symAt n x.1 i ≠ symAt n x.2 i ∧ symAt n y.1 i ≠ symAt n y.2 i ∧
      (g i).1 ≠ symAt n x.2 i ∧ (g i).1 ≠ symAt n y.2 i ∧
      decide ((g i).1 = symAt n x.1 i) = b i ∧ decide ((g i).1 = symAt n y.1 i) = b i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    change part (g 0).1 (b 0) (x.1.1,x.2.1) (y.1.1,y.2.1) *
      parts n (fun j => g j.succ) (fun j => b j.succ) (x.1.2,x.2.2) (y.1.2,y.2.2) ≠ 0 at h
    have hh := mul_ne_zero_iff.mp h
    cases i using Fin.cases with
    | zero => exact part_ne _ _ _ _ hh.1
    | succ j => exact ih _ _ _ _ hh.2 j

end E17.Weak
