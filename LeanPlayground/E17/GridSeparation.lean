module

public import LeanPlayground.E17.GridMaximum
public import LeanPlayground.E17.GridFlatten
public import LeanPlayground.E17.GridThin
public import LeanPlayground.E17.SparseZeroRate

/-!
# The two-qutrit zero-error transformation separates two sparse classes

A row-sparse trace-preserving product family attains the Bell target
exactly. No finite local measurement tree can attain it if at each
leaf at least one party uses at most two nonzero input columns. The restriction here concerns the composed
operators at a terminal transcript, not individual intermediate maps.
-/

@[expose] public noncomputable section
namespace E17.Grid

def localBlock (δ : ℝ) : Prop :=
  ∃ S, SparseRun (H := word 3 2) 1 1 S ∧ testClose S (bellProj (Fin 2)) δ

theorem localBlock.to_prepares {δ : ℝ} (h : localBlock δ) : prepares 3 2 1 δ := by
  obtain ⟨S,hS,he⟩ := h
  have hr := hS.run
  rw [show act 1 1 (copies 3 2) = copies 3 2 by simp [act, Matrix.kronecker]] at hr
  exact ⟨S,hr,he⟩

theorem localBlock.to_sparse {δ : ℝ} (h : localBlock δ) : sparseBlock 3 2 1 δ := by
  obtain ⟨S,hS,he⟩ := h
  exact hS.to_block he

/-- The party with two columns may change from one leaf to another. -/
theorem no_two {S : Bi (Fin 2)} (h : TwoRun (H := word 3 2) 1 1 S) :
    ¬ testClose S (bellProj (Fin 2)) 0 :=
  fun he => impossible (two_plan h he)

theorem no_thin {S : Bi (Fin 2)} (h : ThinRun (H := word 3 2) 1 1 S) :
    ¬ testClose S (bellProj (Fin 2)) 0 :=
  no_two h.two

theorem no_exact : ¬ localBlock 0 := by
  rintro ⟨S,hS,he⟩
  exact no_thin hS.thin he

theorem separation : sparseBlock 3 2 1 0 ∧ ¬ localBlock 0 :=
  ⟨(sparse_one_iff (by decide : 2 ≤ 3)).mpr (by norm_num), no_exact⟩

end E17.Grid
