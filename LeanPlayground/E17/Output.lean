module

public import LeanPlayground.E17.Protocol
public import LeanPlayground.E17.Fidelity

/-!
# Operational outputs of adaptive protocols

Every leaf writes to the same output register. Summing the unnormalised
matrices implements forgetting the public transcript. The two translations
below compare this semantics with the score used in rate calculations.
-/

@[expose] public noncomputable section

namespace E17
open Matrix
open scoped ComplexOrder

/-- Complete protocols with an explicit output matrix, including failures. -/
inductive Run (O : Type) [Fintype O] [DecidableEq O] :
    {H : Type} → [Fintype H] → [DecidableEq H] → Bi H → Bi O → Prop where
  | done {H : Type} [Fintype H] [DecidableEq H] (R : Bi H) (e : H ≃ O) :
      Run O R (act (relabel e) (relabel e) R)
  | round {H J I L : Type} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
      [Fintype I] [Fintype L] {R : Bi H} {A : I → Matrix J H ℂ}
      {B : I → L → Matrix J H ℂ} {S : I → L → Bi O}
      (ha : Complete A) (hb : ∀ i, Complete (B i))
      (next : ∀ i j, Run O (act (A i) (B i j) R) (S i j)) :
      Run O R (∑ i, ∑ j, S i j)

variable {H O : Type} [Fintype H] [DecidableEq H] [Fintype O] [DecidableEq O]
    {R : Bi H} {S : Bi O} {k : ℕ} {s : ℝ}

theorem Run.psd (h : Run O R S) (hr : R.PosSemidef) : S.PosSemidef := by
  induction h with
  | done R e => exact hr.mul_mul_conjTranspose_same (Matrix.kronecker (relabel e) (relabel e))
  | @round _ _ _ _ _ _ _ _ _ _ _ A B _ _ _ _ ih =>
    exact Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_sum _ fun j _ =>
      ih i j (hr.mul_mul_conjTranspose_same (Matrix.kronecker (A i) (B i j)))

theorem Run.trace_eq (h : Run O R S) : S.trace = R.trace := by
  induction h with
  | done R e =>
    have hc := (complete_single (relabel e)).mpr (relabel_complete e)
    simpa using sum_trace_act hc (fun _ => hc) R
  | @round _ _ _ _ _ _ _ _ _ _ R A B _ ha hb _ ih =>
    simp only [Matrix.trace_sum, ih]
    exact sum_trace_act ha hb R

omit [DecidableEq O] in
private theorem overlap_sum {I : Type} [Fintype I] (X : I → Bi O) :
    overlap (∑ i, X i) = ∑ i, overlap (X i) := by
  unfold overlap
  simp only [Matrix.sum_apply, ← Complex.re_sum]
  congr 1
  exact Finset.sum_comm_cycle

/-- Any output of a complete protocol supplies its exact Bell score. -/
theorem Run.score (h : Run O R S) (ho : Fintype.card O = 2 ^ k) :
    Score k R (overlap S) := by
  induction h with
  | done R e =>
    exact Score.localMap (relabel_complete e) (relabel_complete e) (.done _ ho)
  | @round _ _ _ _ _ _ _ _ _ _ _ _ _ S ha hb _ ih =>
    simp only [overlap_sum]
    exact Score.round (s := fun i j => overlap (S i j)) ha hb ih

private theorem reset_complete (H : Type) [Fintype H] [DecidableEq H] (z : O) :
    Complete (fun i : H => (Matrix.single z i 1 : Matrix O H ℂ)) := by
  simp only [Complete, Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same,
    one_mul, Matrix.sum_single_eq_diagonal]
  rfl

/-- Each party reads the input label and prepares the fixed basis state z.
This complete replacement implements a failed branch without postselection. -/
private theorem reset_run (R : Bi H) (z : O) : ∃ S, Run O R S := by
  let A : H → Matrix O H ℂ := fun i => Matrix.single z i 1
  exact ⟨_, Run.round (B := fun _ => A) (reset_complete H z) (fun _ => reset_complete H z)
    (fun i j => Run.done (act (A i) (A j) R) (Equiv.refl O))⟩

omit [DecidableEq H] in
private theorem overlap_relabel (e : H ≃ O) (R : Bi H) :
    overlap (act (relabel e) (relabel e) R) = overlap R := by
  simp only [overlap, relabel_act]
  congr 1
  refine Eq.trans ?_ (e.symm.sum_comp fun i => ∑ j : H, R (i,i) (j,j))
  exact Finset.sum_congr rfl fun i _ =>
    e.symm.sum_comp fun j => R (e.symm i, e.symm i) (j,j)

/-- The score is achievable without discarding any failure probability. -/
theorem Score.run (h : Score k R s) (O : Type) [Fintype O] [DecidableEq O] [Nonempty O]
    (ho : Fintype.card O = 2 ^ k) (hr : R.PosSemidef) :
    ∃ S, Run O R S ∧ s ≤ overlap S := by
  induction h with
  | @done H _ _ R size =>
    let e : H ≃ O := Fintype.equivOfCardEq (size.trans ho.symm)
    exact ⟨_, .done R e, (overlap_relabel e R).symm.le⟩
  | giveUp R =>
    obtain ⟨S, hs⟩ := reset_run R (Classical.arbitrary O)
    exact ⟨S, hs, (overlap_bounds (hs.psd hr)).1⟩
  | @round _ _ _ _ _ _ _ _ _ _ _ A B _ ha hb _ ih =>
    have hsub := fun i j => ih i j
      (hr.mul_mul_conjTranspose_same (Matrix.kronecker (A i) (B i j)))
    choose T hrun hle using hsub
    refine ⟨_, Run.round ha hb hrun, ?_⟩
    simp only [overlap_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j

end E17
