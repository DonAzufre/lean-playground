module

public import LeanPlayground.E17.SteerDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Qutrit steering at a single coordinate

For a given Bob symbol `y`, four rows are active. On the two symbols other
than `y` the columns have two opposite entries of magnitude √2. On `y` the
entries alternate between ±1. The columns are orthogonal to one another
and to the constant column on the active rows.
-/

@[expose] public noncomputable section
namespace E17.Weak

def u (k x : Fin 3) : ℝ := if k = x then 1 else -1

theorem u_unit (k x : Fin 3) : u k x * u k x = 1 := by
  unfold u
  split <;> norm_num

/-- For fixed `y`, the two allowed guesses have opposite cyclic orientations. -/
def forward (j y : Fin 3) : Bool := decide ((j.val + 1) % 3 = y.val)

def D (g : Choice) (k y : Fin 3) : ℝ :=
  if g.1 = y then 0
  else if k = y then sgn g.2
  else if g.2 = forward g.1 y then (if k = g.1 then 0 else Real.sqrt 2)
  else if k = g.1 then -Real.sqrt 2 else 0

theorem D_off (g : Choice) (k : Fin 3) : D g k g.1 = 0 := by
  simp [D]

theorem D_sum (k y : Fin 3) : ∑ g, D g k y = 0 := by
  fin_cases k <;> fin_cases y <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, D, forward, sgn]

theorem D_orth (k l y : Fin 3) :
    ∑ g, D g k y * D g l y = if k = l then 4 else 0 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  fin_cases k <;> fin_cases l <;> fin_cases y <;>
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, D, forward, sgn, h]

theorem D_dot (g : Choice) (x y : Fin 3) (hx : x ≠ y) (hy : g.1 ≠ y) :
    ∑ k, u k x * D g k y = Real.sqrt 2 * sgn (decide (g.1 = x)) - sgn g.2 := by
  rcases g with ⟨j,t⟩
  fin_cases j <;> fin_cases x <;> fin_cases y <;> simp at hx hy
  all_goals cases t <;> norm_num [Fin.sum_univ_three, u, D, forward, sgn] <;> ring

end E17.Weak
