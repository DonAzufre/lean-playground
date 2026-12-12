module

public import LeanPlayground.E17.Registers

/-! The diagonal of a tensor power of the antisymmetric state is
supported on pairs of words with distinct letters at every position. -/

@[expose] public noncomputable section
namespace E17.Merge

def letters {d : ℕ} : {n : ℕ} → word d n → Fin n → Fin d
  | 0, _ => Fin.elim0
  | n + 1, x =>
    let p : Fin d × word d n := x
    Fin.cases p.1 (letters p.2)

private theorem letters_ne_aux {d n : ℕ} (x y : word d n)
    (h : copies d n (x, y) (x, y) ≠ 0) : ∀ i, letters x i ≠ letters y i := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    change Fin d × word d n at x y
    change rho d (x.1, y.1) (x.1, y.1) * copies d n (x.2, y.2) (x.2, y.2) ≠ 0 at h
    refine Fin.cases ?_ ?_
    · change x.1 ≠ y.1
      intro he
      exact h (by simp [rho, wedge, he])
    · intro i
      exact ih x.2 y.2 (right_ne_zero_of_mul h) i

theorem letters_ne {d n : ℕ} (x y : word d n)
    (h : (copies d n (x, y) (x, y)).re ≠ 0) : ∀ i, letters x i ≠ letters y i :=
  letters_ne_aux x y (fun hz => h (by rw [hz, Complex.zero_re]))

end E17.Merge
