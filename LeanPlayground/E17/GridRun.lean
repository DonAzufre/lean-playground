module

public import LeanPlayground.E17.GridLeaf
public import LeanPlayground.E17.Leaf

/-!
# Local measurement trees with terminal constraints

The accumulated maps from the original nine-dimensional registers are
tracked at every node. The terminal predicate may depend on both maps.
On an exact tree every leaf has zero Bell loss, including leaves of zero
probability. A proof that these leaves admit plans suffices to construct
a plan at the root by summing local column weights over siblings.
-/

@[expose] public noncomputable section
namespace E17.Grid
open Matrix
open scoped ComplexOrder

abbrev Terminal := Matrix (Fin 2) (word 3 2) ℂ → Matrix (Fin 2) (word 3 2) ℂ → Prop

/-- A finite LOCC tree with a condition on each pair of terminal operators. -/
inductive Tree (P : Terminal) :
    {H : Type} → [Fintype H] → [DecidableEq H] →
    Matrix H (word 3 2) ℂ → Matrix H (word 3 2) ℂ → Bi (Fin 2) → Prop where
  | done {H : Type} [Fintype H] [DecidableEq H] {U V : Matrix H (word 3 2) ℂ}
      (e : H ≃ Fin 2) (h : P (relabel e * U) (relabel e * V)) :
      Tree P U V (act (relabel e * U) (relabel e * V) (copies 3 2))
  | round {H J I L : Type} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
      [Fintype I] [Fintype L] {U V : Matrix H (word 3 2) ℂ}
      {A : I → Matrix J H ℂ} {B : I → L → Matrix J H ℂ} {S : I → L → Bi (Fin 2)}
      (ha : Complete A) (hb : ∀ i, Complete (B i))
      (next : ∀ i j, Tree P (A i * U) (B i j * V) (S i j)) :
      Tree P U V (∑ i, ∑ j, S i j)

/-- Both maps have at most one nonzero entry per row. -/
abbrev SparseRun {H : Type} [Fintype H] [DecidableEq H] :=
  Tree (H := H) (fun A B => RowSparse A ∧ RowSparse B)

/-- At least one map is row-sparse. The party may vary with the transcript. -/
abbrev ThinRun {H : Type} [Fintype H] [DecidableEq H] :=
  Tree (H := H) (fun A B => RowSparse A ∨ RowSparse B)

variable {P : Terminal} {H J I : Type} [Fintype H] [DecidableEq H] [Fintype J] [Fintype I]
    {U V : Matrix H (word 3 2) ℂ} {S : Bi (Fin 2)}

theorem Tree.run (h : Tree P U V S) :
    Run (Fin 2) (act U V (copies 3 2)) S := by
  induction h with
  | done e _ =>
    rw [← act_act]
    exact .done _ e
  | round ha hb _ ih =>
    exact Run.round ha hb fun i j => by rw [act_act]; exact ih i j

private theorem of_run {R : Bi H} (h : Run (Fin 2) R S)
    (he : R = act U V (copies 3 2)) : Tree (fun _ _ => True) U V S := by
  induction h with
  | done R e =>
    rw [he, act_act]
    exact .done e trivial
  | round ha hb _ ih =>
    exact .round ha hb fun i j => ih i j (by rw [he, act_act])

/-- With a vacuous terminal predicate the tree records exactly the original runs. -/
theorem unrestricted_iff :
    Tree (fun _ _ => True) (H := word 3 2) 1 1 S ↔ Run (Fin 2) (copies 3 2) S := by
  constructor
  · intro h
    simpa [act, Matrix.kronecker] using h.run
  · intro h
    exact of_run h (by simp [act, Matrix.kronecker])

theorem Tree.mono {Q : Terminal} (h : Tree P U V S)
    (hPQ : ∀ A B, P A B → Q A B) : Tree Q U V S := by
  induction h with
  | done e he => exact .done e (hPQ _ _ he)
  | round ha hb _ ih => exact .round ha hb ih

theorem SparseRun.run (h : SparseRun U V S) :
    Run (Fin 2) (act U V (copies 3 2)) S := Tree.run h

theorem ThinRun.run (h : ThinRun U V S) :
    Run (Fin 2) (act U V (copies 3 2)) S := Tree.run h

theorem SparseRun.thin (h : SparseRun U V S) : ThinRun U V S :=
  Tree.mono h fun _ _ he => .inl he.1

omit [DecidableEq H] in
theorem weights_nonneg (U : Matrix H (word 3 2) ℂ) : 0 ≤ weights U := by
  intro x
  exact (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self U).diag_nonneg).1

theorem weights_one : weights (J := word 3 2) 1 = (fun _ => 1) := by
  funext x
  simp [weights]
  exact congrArg Complex.re (Matrix.one_apply_eq (α := ℂ) (⟨x.1,x.2,()⟩ : word 3 2))

theorem weights_sum {A : I → Matrix J H ℂ} (ha : Complete A) (U : Matrix H (word 3 2) ℂ) :
    (∑ i, weights (A i * U)) = weights U := by
  have he : (∑ i, (A i * U)ᴴ * (A i * U)) = Uᴴ * U := by
    unfold Complete at ha
    have hi (i : I) : (A i * U)ᴴ * (A i * U) = Uᴴ * ((A i)ᴴ * A i) * U := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp only [hi, ← Matrix.sum_mul, ← Matrix.mul_sum, ha, Matrix.mul_one]
  funext x
  simp only [Finset.sum_apply, weights, ← Complex.re_sum]
  have hx (z : word 3 2) : (∑ i, ((A i * U)ᴴ * (A i * U)) z z) = (Uᴴ * U) z z := by
    rw [← Matrix.sum_apply, he]
  exact congrArg Complex.re (hx (x.1,x.2,()))

private theorem weights_relabel (e : H ≃ Fin 2) (U : Matrix H (word 3 2) ℂ) :
    weights (relabel e * U) = weights U := by
  funext x
  simp only [weights, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (relabel e)ᴴ, relabel_complete, Matrix.one_mul]

private theorem sum_left {p : I → W} {q : W} (hq : 0 ≤ q) (h : ∀ i, Plan (p i) q) :
    Plan (∑ i, p i) q := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact .leaf le_rfl hq (.inl fun x _ hx => (hx rfl).elim)
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact .left (h i) ih

private theorem sum_right {p : W} {q : I → W} (hp : 0 ≤ p) (h : ∀ i, Plan p (q i)) :
    Plan p (∑ i, q i) := by
  classical
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact .leaf hp le_rfl (.inl fun _ y _ hy => (hy rfl).elim)
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact .right (h i) ih

private def loss (R : Bi (Fin 2)) := R.trace.re * 2 - overlap R

private theorem loss_nonneg {R : Bi (Fin 2)} (h : Tree P U V R) : 0 ≤ loss R := by
  have hp := (copies_state (by decide : 2 ≤ 3) 2).1.mul_mul_conjTranspose_same
    (Matrix.kronecker U V)
  apply sub_nonneg.mpr
  simpa only [Fintype.card_fin, Nat.cast_ofNat, mul_comm] using (overlap_bounds (h.run.psd hp)).2

private theorem loss_sum (T : I → Bi (Fin 2)) : loss (∑ i, T i) = ∑ i, loss (T i) := by
  have he : overlap (∑ i, T i) = ∑ i, overlap (T i) := by
    unfold overlap
    simp only [Matrix.sum_apply, ← Complex.re_sum]
    congr 1
    exact Finset.sum_comm_cycle
  simp only [loss, Matrix.trace_sum, Complex.re_sum, he, Finset.sum_sub_distrib, Finset.sum_mul]

private theorem eq_zero {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = 0) (i : I) :
    f i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hf j)).mp hs i (Finset.mem_univ _)

/-- Local condition needed to turn an exact tree into a weight plan. -/
def Sound (P : Terminal) : Prop :=
  ∀ {A B : Matrix (Fin 2) (word 3 2) ℂ}, P A B →
    (act A B (copies 3 2)).trace.re * 2 = overlap (act A B (copies 3 2)) →
    Plan (weights A) (weights B)

theorem Tree.plan (h : Tree P U V S) (hp : Sound P) (he : S.trace.re * 2 = overlap S) :
    Plan (weights U) (weights V) := by
  replace he : loss S = 0 := sub_eq_zero.mpr he
  induction h with
  | done e hu =>
    have ht := hp hu (sub_eq_zero.mp he)
    rwa [weights_relabel, weights_relabel] at ht
  | @round H J I L _ _ _ _ _ _ U V A B T ha hb next ih =>
    have hn (i : I) (j : L) : 0 ≤ loss (T i j) := loss_nonneg (next i j)
    simp only [loss_sum] at he
    have hz (i : I) : ∑ j, loss (T i j) = 0 :=
      eq_zero (fun i => Finset.sum_nonneg fun j _ => hn i j) he i
    rw [← weights_sum ha U]
    apply sum_left (weights_nonneg V)
    intro i
    rw [← weights_sum (hb i) V]
    exact sum_right (weights_nonneg _) fun j => ih i j (eq_zero (hn i) (hz i) j)

theorem Tree.initial_plan (h : Tree P (H := word 3 2) 1 1 S) (hp : Sound P)
    (he : testClose S (bellProj (Fin 2)) 0) : Plan (fun _ => 1) (fun _ => 1) := by
  have hr := h.run
  have hid : act 1 1 (copies 3 2) = copies 3 2 := by simp [act, Matrix.kronecker]
  rw [hid] at hr
  have hin := copies_state (by decide : 2 ≤ 3) 2
  have ht := hr.trace_eq.trans hin.2
  have hu := (overlap_bounds (hr.psd hin.1)).2
  have hl := he.bell_error
  simp only [ht, Fintype.card_fin, Nat.cast_ofNat, Complex.one_re, mul_one] at hl hu
  have hx : S.trace.re * 2 = overlap S := by rw [ht, Complex.one_re]; linarith only [hl,hu]
  simpa only [weights_one] using h.plan hp hx

private theorem sparse_sound : Sound (fun A B => RowSparse A ∧ RowSparse B) := by
  intro A B h he
  exact Plan.leaf (weights_nonneg _) (weights_nonneg _) (leaf_classify h.1 h.2 he)

theorem SparseRun.plan (h : SparseRun U V S) (he : S.trace.re * 2 = overlap S) :
    Plan (weights U) (weights V) := Tree.plan h sparse_sound he

theorem initial_plan (h : SparseRun (H := word 3 2) 1 1 S)
    (he : testClose S (bellProj (Fin 2)) 0) : Plan (fun _ => 1) (fun _ => 1) :=
  Tree.initial_plan h sparse_sound he

end E17.Grid
