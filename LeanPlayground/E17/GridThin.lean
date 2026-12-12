module

public import LeanPlayground.E17.GridRun
public import LeanPlayground.E17.GridBalance
public import LeanPlayground.E17.GridPartner
public import LeanPlayground.E17.GridMatchPlan

/-!
# Two occupied columns on one side of each transcript suffice

Simultaneously exchanging the parties preserves every input copy. It
also preserves the trace and Bell overlap of the output. Thus either
choice of the constrained party yields a plan at an exact leaf.
-/

@[expose] public noncomputable section
namespace E17.Grid
open Matrix

private theorem swap_copies (d n : ℕ) (x y : word d n × word d n) :
    copies d n x y = copies d n x.swap y.swap := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change rho d (x.1.1,x.2.1) (y.1.1,y.2.1) *
        copies d n (x.1.2,x.2.2) (y.1.2,y.2.2) =
      rho d (x.2.1,x.1.1) (y.2.1,y.1.1) * copies d n (x.2.2,x.1.2) (y.2.2,y.1.2)
    congr 1
    · simp only [rho, Matrix.smul_apply, wedge, Matrix.of_apply, and_comm]
    · exact ih _ _

private theorem swap_loss {d n : ℕ}
    (A B : Matrix (Fin 2) (word d n) ℂ) :
    (act B A (copies d n)).trace.re * 2 - overlap (act B A (copies d n)) =
      (act A B (copies d n)).trace.re * 2 - overlap (act A B (copies d n)) := by
  let e := Equiv.prodComm (Fin 2) (Fin 2)
  let f := Equiv.prodComm (word d n) (word d n)
  have hk : Matrix.kronecker B A = (Matrix.kronecker A B).submatrix e f := by
    ext i j
    exact mul_comm _ _
  have hr : copies d n = (copies d n).submatrix f f := by
    ext i j
    exact swap_copies _ _ i j
  have hs : act B A (copies d n) = (act A B (copies d n)).submatrix e e := by
    unfold act
    conv_lhs =>
      rw [hk, hr, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
        Matrix.submatrix_mul_equiv]
  rw [hs]
  have ht : ((act A B (copies d n)).submatrix e e).trace = (act A B (copies d n)).trace :=
    e.sum_comp fun x => act A B (copies d n) x x
  rw [ht]
  rfl

/-- At least one party has at most two nonzero columns in their accumulated
map. The party and the occupied columns can depend on the transcript. -/
abbrev TwoRun {H : Type} [Fintype H] [DecidableEq H] :=
  Tree (H := H) (fun A B => TwoColumns A ∨ TwoColumns B)

variable {H : Type} [Fintype H] [DecidableEq H]
    {U V : Matrix H (word 3 2) ℂ} {S : Bi (Fin 2)}

theorem TwoRun.run (h : TwoRun U V S) :
    Run (Fin 2) (act U V (copies 3 2)) S := Tree.run h

theorem ThinRun.two (h : ThinRun U V S) : TwoRun U V S :=
  Tree.mono h fun _ _ he => he.imp two_of_sparse two_of_sparse

private theorem two_left : Sound (fun A _ => TwoColumns A) := by
  intro A B ha he
  rcases partner_of_two ha he with hn|hm
  · exact .leaf (weights_nonneg _) (weights_nonneg _) (.inl hn)
  · exact hm.plan (weights_nonneg _) (weights_nonneg _)

theorem two_sound : Sound (fun A B => TwoColumns A ∨ TwoColumns B) := by
  intro A B h he
  rcases h with ha|hb
  · exact two_left ha he
  · apply Plan.swap
    apply two_left hb
    exact sub_eq_zero.mp ((swap_loss A B).trans (sub_eq_zero.mpr he))

theorem TwoRun.plan (h : TwoRun U V S) (he : S.trace.re * 2 = overlap S) :
    Plan (weights U) (weights V) := Tree.plan h two_sound he

theorem two_plan (h : TwoRun (H := word 3 2) 1 1 S)
    (he : testClose S (bellProj (Fin 2)) 0) : Plan (fun _ => 1) (fun _ => 1) :=
  Tree.initial_plan h two_sound he

theorem thin_sound : Sound (fun A B => RowSparse A ∨ RowSparse B) := by
  intro A B h
  exact two_sound (h.imp two_of_sparse two_of_sparse)

theorem ThinRun.plan
    (h : ThinRun U V S) (he : S.trace.re * 2 = overlap S) : Plan (weights U) (weights V) :=
  Tree.plan h thin_sound he

theorem thin_plan (h : ThinRun (H := word 3 2) 1 1 S)
    (he : testClose S (bellProj (Fin 2)) 0) : Plan (fun _ => 1) (fun _ => 1) :=
  Tree.initial_plan h thin_sound he

end E17.Grid
