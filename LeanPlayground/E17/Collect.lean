module

public import LeanPlayground.E17.Blocks
public import LeanPlayground.E17.Deletion
public import LeanPlayground.E17.Trials

/-!
# Collecting a fixed number of successful local conversions

The extra input T stores all the previously retained systems. The induction
leaves it untouched on a failed measurement and moves one more system into it
on success. Once the quota is met we discard all the unprocessed inputs.
-/

@[expose] public noncomputable section
namespace E17
open Matrix
open scoped ComplexOrder
variable {H J K : Type} [Fintype H] [Fintype J] [Fintype K]
  [DecidableEq H] [DecidableEq J] [DecidableEq K] {s : ℝ} {k d : ℕ}

private theorem score_assoc {R : Bi H} {S : Bi J} {T : Bi K}
    (h : Score k (par R (par S T)) s) : Score k (par (par R S) T) s := by
  apply Score.reindex (Equiv.prodAssoc H J K) _ h
  intro x y
  exact mul_assoc _ _ _

private theorem score_move {R : Bi H} {S : Bi J} {T : Bi K}
    (h : Score k (par (par R S) T) s) : Score k (par S (par R T)) s := by
  let e : (J × H × K) ≃ ((H × J) × K) :=
    ⟨fun x => ((x.2.1, x.1), x.2.2), fun x => (x.1.2, x.1.1, x.2), fun _ => rfl, fun _ => rfl⟩
  apply Score.reindex e _ h
  intro x y
  simp only [par, Matrix.of_apply, e, Equiv.coe_fn_symm_mk]
  ring

private theorem score_swap {R : Bi H} {S : Bi J} {T : Bi K}
    (h : Score k (par S (par R T)) s) : Score k (par R (par S T)) s := by
  let e : (H × J × K) ≃ (J × H × K) :=
    ⟨fun x => (x.2.1,x.1,x.2.2), fun x => (x.2.1,x.1,x.2.2), fun _ => rfl, fun _ => rfl⟩
  apply Score.reindex e _ h
  intro x y
  exact mul_left_comm _ _ _

private theorem score_unit {T : Bi H} (h : Score k (par trivialPair T) s) :
    Score k T s := by
  let e : H ≃ Unit × H := ⟨fun x => ((), x), Prod.snd, fun _ => rfl, fun _ => rfl⟩
  apply Score.reindex e _ h
  rintro ⟨⟨⟨⟩,a⟩,⟨⟨⟩,b⟩⟩ ⟨⟨⟨⟩,c⟩,⟨⟨⟩,d⟩⟩
  exact (one_mul _).symm

private theorem score_unit_right {T : Bi H} :
    Score k (par T trivialPair) s ↔ Score k T s := by
  let e : H ≃ H × Unit := ⟨fun x => (x, ()), Prod.fst, fun _ => rfl, fun _ => rfl⟩
  constructor
  · intro h
    apply Score.reindex e _ h
    rintro ⟨⟨a,⟨⟩⟩,⟨b,⟨⟩⟩⟩ ⟨⟨c,⟨⟩⟩,⟨d,⟨⟩⟩⟩
    exact (mul_one _).symm
  · intro h
    apply Score.reindex e.symm _ h
    intro x y
    exact mul_one _

def fraction (d : ℕ) : ℝ := ((d:ℝ)-1)/d

theorem fraction_bounds (hd : 2 ≤ d) : 0 < fraction d ∧ fraction d ≤ 1 := by
  have h : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  unfold fraction
  have hp : 0 < (d:ℝ) := by linarith
  exact ⟨div_pos (sub_pos.mpr h) hp, (div_le_iff₀ hp).mpr (by linarith)⟩

private theorem act_id (T : Bi H) :
    act (1 : Matrix H H ℂ) (1 : Matrix H H ℂ) T = T := by
  simp [act, Matrix.kronecker]

/-- Success executes the first continuation, failure the second.
The front pair is consumed on either branch. -/
private theorem score_trial (hd : 2 ≤ d) {T : Bi H} {a b : ℝ}
    (yes : Score k (par (rho d) T) a) (no : Score k T b) :
    Score k (par (rho (d+1)) T) (fraction d * a + (1 - fraction d) * b) := by
  let f (_ : Fin (d+1)) (j : Bool) : ℝ :=
    if j then fraction d / (d+1) * a else (1 / (d:ℝ)) / (d+1) * b
  have hp : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp' : (d:ℝ) + 1 ≠ 0 := by positivity
  have he : fraction d * a + (1 - fraction d) * b = ∑ i, ∑ j, f i j := by
    simp [f, fraction, nsmul_eq_mul]
    field_simp
    ring
  rw [he]
  have ha : Complete (@alice d) := alice_complete hd
  have hb (i : Fin (d+1)) : Complete (bob i) := bob_complete hd i
  apply Score.round (s := f) (B := fun i j => Matrix.kronecker (bob i j) (1 : Matrix H H ℂ))
    (ha.parId H) (fun i => (hb i).parId H)
  intro i j
  rw [act_par, act_id]
  cases j with
  | true =>
    rw [deletion_success hd]
    have eq (x : ℝ) : par (x • rho d) T = x • par (rho d) T := by
      ext u v
      simp only [par, Matrix.of_apply, Matrix.smul_apply, smul_mul_assoc]
    rw [eq]
    exact yes.scale _
  | false =>
    have hf := ((rho_psd (d := d+1) (by omega)).mul_mul_conjTranspose_same
      (Matrix.kronecker (alice i) (bob i false))).isHermitian
    have h := no.discard (act (alice i) (bob i false) (rho (d+1))) hf
    rw [deletion_failure hd] at h
    exact h

/-- Collect the requested quota while preserving an arbitrary auxiliary register. -/
theorem collect_aux (hd : 2 ≤ d) (n m : ℕ) (T : Bi H)
    (h : Score k (par (copies d m) T) s) :
    Score k (par (copies (d+1) n) T) (win (fraction d) n m * s) := by
  induction n generalizing H m with
  | zero =>
    cases m with
    | zero => rw [win_zero, one_mul]; exact h
    | succ m => rw [win_zero_succ, zero_mul]; exact .giveUp _
  | succ n ih =>
    cases m with
    | zero =>
      rw [win_zero, one_mul]
      have hv := copies_state (d := d+1) (by omega) (n+1)
      have ht := (score_unit (T := T) h).discard _ hv.1.isHermitian
      rwa [hv.2, Complex.one_re, one_mul] at ht
    | succ m =>
      rw [win_succ_succ, add_mul, mul_assoc, mul_assoc]
      apply score_assoc
      apply score_trial hd
      · apply score_swap
        exact ih m (par (rho d) T) (score_move (R := rho d) (S := copies d m) h)
      · exact ih (m+1) T h

/-- Exact score of the fixed-quota protocol, with zero credited on shortage. -/
theorem collect (hd : 2 ≤ d) (n m : ℕ) (h : Score k (copies d m) s) :
    Score k (copies (d+1) n) (win (fraction d) n m * s) :=
  score_unit_right.mp (collect_aux hd n m trivialPair (score_unit_right.mpr h))

end E17
