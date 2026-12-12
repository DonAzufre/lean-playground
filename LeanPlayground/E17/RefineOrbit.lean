module

public import LeanPlayground.E17.RefineBasic

/-! # Orbits under exchanges with the first replica -/
@[expose] public noncomputable section
namespace E17.Refine
variable {m : ℕ}

theorem count_exch (i : Fin m) (x : Row m) : count (exch i x) = count x := by
  funext a
  rw [count, count, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr ((Equiv.swap none (some i)).subtypeEquiv (fun j => Iff.rfl))

theorem orbit_induction (x : Row m) {P : Row m → Prop} (base : P x)
    (step : ∀ z i, P z → P (exch i z)) {y : Row m} (h : count y = count x) : P y := by
  let e (a : Qut) : {i // y i = a} ≃ {i // x i = a} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      exact congrFun h a)
  let f : Equiv.Perm (Rep m) := (Equiv.sigmaFiberEquiv y).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv x))
  have he : y = x ∘ f := funext fun i => (e (y i) ⟨i, rfl⟩).property.symm
  rw [he]
  refine Equiv.Perm.swap_induction_on' (motive := fun g => P (x ∘ g)) f base ?_
  intro g i j hij hg
  cases i with
  | none =>
    cases j with
    | none => contradiction
    | some j => exact step _ j hg
  | some i =>
    cases j with
    | none =>
      rw [Equiv.swap_comm]
      exact step _ i hg
    | some j =>
      rw [← Equiv.swap_mul_swap_mul_swap (show (some j : Rep m) ≠ none by simp)
        (show some j ≠ some i from Ne.symm hij), Equiv.swap_comm (some j) none]
      exact step _ i (step _ j (step _ i hg))

end E17.Refine
