module

public import LeanPlayground.E17.LiftDefs
public import LeanPlayground.E17.LiftLocal
public import LeanPlayground.E17.Registers

/-!
# Orthogonal steering columns for a block in arbitrary dimension

The reference column is constant on all admissible guesses. A labelled
column replaces the reference factor at exactly one coordinate. The
sum over guesses thus factors into the one-coordinate inner products.
-/

@[expose] public noncomputable section
namespace E17.Weak.Lift

variable {d n : ℕ}

/-- Bob's column at a fixed word, with zero amplitude on excluded rows. -/
def bobCol (g : Picks d n) (i : Option (Fin n × Fin (d + 1))) (y : Fin n → Fin (d + 1)) : ℝ :=
  if ∀ j, (g j).1 ≠ y j then
    match i with
    | none => 1
    | some (j, k) => D (g j) k (y j)
  else 0

private def factorCol : Option (Fin (d + 1)) → Pick d → Fin (d + 1) → ℝ
  | none, g, y => if g.1 = y then 0 else 1
  | some k, g, y => D g k y

private theorem factor_off (i : Option (Fin (d + 1))) (g : Pick d) :
    factorCol i g g.1 = 0 := by
  cases i <;> simp [factorCol, D_off]

private theorem factor_cross (hd : 2 ≤ d) (k y : Fin (d + 1)) :
    ∑ g, factorCol none g y * factorCol (some k) g y = 0 := by
  refine Eq.trans ?_ (D_sum hd k y)
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h : g.1 = y
  · subst y
    simp [factorCol, D_off]
  · simp [factorCol, h]

private theorem factor_orth (hd : 2 ≤ d) (i l : Option (Fin (d + 1))) (y : Fin (d + 1)) :
    ∑ g, factorCol i g y * factorCol l g y = if i = l then 4 * (d : ℝ) else 0 := by
  match i, l with
  | none, none =>
    rw [Fintype.sum_prod_type, Fin.sum_univ_succAbove _ y]
    simp [factorCol, Fin.succAbove_ne]
    ring
  | none, some k => exact factor_cross hd k y
  | some k, none => simpa [mul_comm] using factor_cross hd k y
  | some k, some m => simp only [factorCol, D_orth hd, Option.some.injEq]

private def label : Option (Fin n × Fin (d + 1)) → Fin n → Option (Fin (d + 1))
  | none, _ => none
  | some (j, k), t => if t = j then some k else none

private theorem label_injective :
    Function.Injective (label (n := n) (d := d)) := by
  rintro (_ | ⟨j, k⟩) (_ | ⟨l, m⟩) h
  · rfl
  · simpa [label] using congrFun h l
  · simpa [label] using congrFun h j
  · have he := congrFun h j
    by_cases hj : j = l
    · subst l
      simp [label] at he
      rw [he]
    · simp [label, hj] at he

private theorem bobCol_prod (g : Picks d n) (i : Option (Fin n × Fin (d + 1))) (y : Fin n → Fin (d + 1)) :
    bobCol g i y = ∏ t, factorCol (label i t) (g t) (y t) := by
  unfold bobCol
  split
  next h =>
    rcases i with _ | ⟨j, k⟩
    · simp [label, factorCol, h]
    · rw [Finset.prod_eq_single j]
      · simp [label, factorCol]
      · intro t _ ht
        simp [label, ht, factorCol, h]
      · simp
  next h =>
    push Not at h
    obtain ⟨j, hj⟩ := h
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [← hj, factor_off])

/-- For each word the columns are pairwise orthogonal, each having
squared norm `(4 * d) ^ n`. -/
theorem bob_orth (hd : 2 ≤ d) (i l : Option (Fin n × Fin (d + 1))) (y : Fin n → Fin (d + 1)) :
    (∑ g : Picks d n, bobCol g i y * bobCol g l y) = if i = l then (4 * (d : ℝ)) ^ n else 0 := by
  simp only [bobCol_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Pick d)
    (fun t g => factorCol (label i t) g (y t) * factorCol (label l t) g (y t))]
  simp only [factor_orth hd]
  by_cases h : i = l
  · simp [h]
  · obtain ⟨t, ht⟩ := Function.ne_iff.mp (label_injective.ne h)
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (ite_eq_right ht)

end E17.Weak.Lift
