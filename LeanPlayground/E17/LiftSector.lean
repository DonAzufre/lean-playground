module

public import LeanPlayground.E17.LiftRead

/-!
# Decomposition into sectors for a dimension reduction

The reported coordinate is absent from Bob's side. In each nonzero
matrix entry Alice's row and column agree on membership in the retained
subspace. Splitting the state into these sectors therefore preserves
coherence within each retained copy.
-/

@[expose] public noncomputable section
namespace E17.Weak.Lift
open Matrix

variable {d : ℕ}

def symAt : (n : ℕ) → word (d+1) n → Fin n → Fin (d+1)
  | 0, _, i => Fin.elim0 i
  | n+1, x, i => Fin.cases x.1 (fun j => symAt n x.2 j) i

private theorem split_one (hd : 2 ≤ d) (j : Fin (d+1)) (x y : Fin (d+1) × Fin (d+1))
    (hx : j ≠ x.2) (hy : j ≠ y.2) :
    rho (d+1) x y = ∑ b, (mult d b / ((d:ℝ)+1)) • part j b x y := by
  have he (b : Bool) : (mult d b / ((d:ℝ)+1)) • part j b x y =
      if decide (j = x.1) = b ∧ decide (j = y.1) = b then rho (d+1) x y else 0 := by
    simp only [part, Matrix.of_apply, ne_eq, hx, hy, not_false_eq_true, true_and]
    split
    · have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have h1 : 0 < mult d b := by unfold mult; split <;> linarith
      rw [smul_smul, div_mul_div_comm, mul_comm ((d:ℝ)+1), div_self (by positivity), one_smul]
    · exact smul_zero _
  simp only [he, Fintype.sum_bool]
  by_cases h : x.1 = y.1
  · rw [h]
    cases decide (j = y.1) <;> simp
  by_cases e : x.1 = y.2 ∧ x.2 = y.1
  · have hj : j ≠ x.1 := e.1.symm ▸ hy
    have hj' : j ≠ y.1 := e.2 ▸ hx
    simp [hj, hj']
  have hz : rho (d+1) x y = 0 := by simp [rho, wedge, h, e]
  simp [hz]

theorem split_parts (hd : 2 ≤ d) (n : ℕ) (g : Picks d n)
    (x y : word (d+1) n × word (d+1) n)
    (hx : ∀ i, (g i).1 ≠ symAt n x.2 i) (hy : ∀ i, (g i).1 ≠ symAt n y.2 i) :
    copies (d+1) n x y = ∑ b, factors d b • parts n g b x y := by
  induction n with
  | zero =>
    change trivialPair x y = ∑ b : Hit 0, factors d b • trivialPair x y
    simp [factors]
  | succ n ih =>
    let g' (i : Fin n) := g i.succ
    let x' : word (d+1) n × word (d+1) n := (x.1.2,x.2.2)
    let y' : word (d+1) n × word (d+1) n := (y.1.2,y.2.2)
    let X := (x.1.1,x.2.1)
    let Y := (y.1.1,y.2.1)
    have h := split_one hd (g 0).1 X Y (hx 0) (hy 0)
    have ht := ih g' x' y' (fun i => hx i.succ) (fun i => hy i.succ)
    rw [← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => Bool)), Fintype.sum_prod_type]
    change rho (d+1) X Y * copies (d+1) n x' y' = ∑ a : Bool, ∑ b : Hit n,
      factors d (Fin.cons a b) • (part (g 0).1 a X Y * parts n g' b x' y')
    rw [h, ht, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul, factors,
      Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm (∏ i, _)]

theorem parts_ne (_hd : 2 ≤ d) (n : ℕ) (g : Picks d n) (b : Hit n)
    (x y : word (d+1) n × word (d+1) n) (h : parts n g b x y ≠ 0) (i : Fin n) :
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

end E17.Weak.Lift
