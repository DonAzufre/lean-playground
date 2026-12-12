module

public import LeanPlayground.E17.WeakRead
public import LeanPlayground.E17.LiftPair

/-!
# Reading the announced restrictions across a block

The continuation acts on the entire mixture. Each local measurement
selects a submixture indexed by Alice's outcome. A hit retains one copy
of the lower dimensional state. A miss leaves all other pairs intact.
-/

@[expose] public noncomputable section
namespace E17.Weak.Lift

open Matrix

/-- A tensor product of the sectors for Bob's public record and the
hidden hit pattern. -/
def parts {d : ℕ} : (n : ℕ) → Picks d n → Hit n → Bi (word (d+1) n)
  | 0, _, _ => trivialPair
  | n+1, g, b => par (part (g 0).1 (b 0))
      (parts n (fun i => g i.succ) (fun i => b i.succ))

variable {d : ℕ} {X H : Type} [Fintype X] [Fintype H] [DecidableEq H] {k : ℕ}

private theorem choose_step (hd : 2 ≤ d) (j : Fin (d+1)) (e : X → Bool) (w : X → ℝ)
    (R : X → Bi H) (b : Bool) :
    act (Matrix.kronecker (chooseA j b) (1 : Matrix H H ℂ))
        (Matrix.kronecker (chooseA j false) (1 : Matrix H H ℂ))
        (∑ i, w i • par (part j (e i)) (R i)) =
      par (if b then waste d else rho d) (∑ i, (if b = e i then w i else 0) • R i) := by
  have he (T : Bi H) : act 1 1 T = T := by simp [act, Matrix.kronecker]
  rw [act_mix, mix_par]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [act_par, choose_action hd, he]
  by_cases h : b = e i
  · simp [h]
  ext x y
  simp [h, par]

private theorem read_one (hd : 2 ≤ d) (j : Fin (d+1)) (e : X → Bool) (w : X → ℝ) (R : X → Bi H)
    (s t : X → ℝ)
    (yes : ∀ v : X → ℝ, Score k (par (rho d) (∑ i, v i • R i)) (∑ i, v i * s i))
    (no : ∀ v : X → ℝ, Score k (∑ i, v i • R i) (∑ i, v i * t i)) :
    Score k (∑ i, w i • par (part j (e i)) (R i))
      (∑ i, w i * (if e i then t i else s i)) := by
  let v (b : Bool) (i : X) := if b = e i then w i else 0
  let f (b c : Bool) : ℝ := if c then 0 else ∑ i, v b i * (if b then t i else s i)
  have hf : (∑ i, w i * (if e i then t i else s i)) = ∑ b, ∑ c, f b c := by
    simp only [Fintype.sum_bool, f, Bool.false_eq_true, ite_false, ite_true, zero_add,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold v
    cases e i <;> simp
  rw [hf]
  apply Score.round (s := f)
    (A := fun b => Matrix.kronecker (chooseA j b) (1 : Matrix H H ℂ))
    (B := fun _ c => Matrix.kronecker (chooseA j c) (1 : Matrix H H ℂ))
    ((choose_complete hd j).parId H) (fun _ => (choose_complete hd j).parId H)
  intro b c
  cases c with
  | true => exact .giveUp _
  | false =>
    rw [choose_step hd]
    cases b with
    | false => exact yes (v false)
    | true =>
      have hw := (no (v true)).discard (waste d) (waste_hermitian hd)
      rw [waste_trace hd, Complex.one_re, one_mul] at hw
      exact hw

private theorem hits_tail {n : ℕ} (e : Hit (n+1)) :
    hits e = if e 0 then hits (fun i : Fin n => e i.succ)
      else hits (fun i : Fin n => e i.succ) + 1 := by
  unfold hits
  rw [Fin.sum_univ_succ]
  split <;> simp [Nat.add_comm]

/-- Bob's public record determines all measurements. The hidden hit
patterns only enter in the analysis of each observed submixture. -/
theorem read_many (hd : 2 ≤ d) (n : ℕ) (g : Picks d n) (e : X → Hit n)
    (w : X → ℝ) (T : Bi H) (f : ℕ → ℝ)
    (h : ∀ m, Score k (par (copies d m) T) (f m)) :
    Score k (∑ i, w i • par (parts n g (e i)) T) (∑ i, w i * f (hits (e i))) := by
  induction n generalizing H f w with
  | zero =>
    have h0 : Score k (par trivialPair T) (f 0) := h 0
    simp only [hits, Fin.sum_univ_zero]
    have hz := h0.scale (∑ i, w i)
    rw [Finset.sum_smul, Finset.sum_mul] at hz
    exact hz
  | succ n ih =>
    let g' (j : Fin n) := g j.succ
    let e' (i : X) (j : Fin n) := e i j.succ
    let S (i : X) := parts n g' (e' i)
    let R (i : X) := par (S i) T
    have hx : (∑ i, w i * f (hits (e i))) =
        ∑ i, w i * (if e i 0 then f (hits (e' i)) else f (hits (e' i) + 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hits_tail, apply_ite f]
    rw [hx]
    let src := ∑ i, w i • par (part (g 0).1 (e i 0)) (R i)
    suffices Score k src (∑ i, w i * (if e i 0 then f (hits (e' i))
        else f (hits (e' i) + 1))) by
      change Score k (∑ i, w i • par (par (part (g 0).1 (e i 0)) (S i)) T) _
      apply Score.reindex (Equiv.prodAssoc (Fin (d+1)) (word (d+1) n) H) _ this
      intro x y
      simp only [src, Matrix.sum_apply, Matrix.smul_apply]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      exact mul_assoc _ _ _
    apply read_one hd (g 0).1 (fun i => e i 0) w R (fun i => f (hits (e' i) + 1))
      (fun i => f (hits (e' i)))
    · intro v
      have ht (m : ℕ) : Score k (par (copies d m) (par (rho d) T)) (f (m+1)) :=
        (score_move _ _ _).mp ((score_assoc _ _ _).mp (h (m+1)))
      have hi := ih g' e' v (par (rho d) T) (fun m => f (m+1)) ht
      rw [mix_par]
      let p : Fin d × (word (d+1) n) × H ≃ (word (d+1) n) × Fin d × H :=
        ⟨fun x => (x.2.1,x.1,x.2.2), fun x => (x.2.1,x.1,x.2.2), fun _ => rfl, fun _ => rfl⟩
      apply Score.reindex p _ hi
      intro x y
      simp only [Matrix.sum_apply, Matrix.smul_apply]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      exact mul_left_comm _ _ _
    · intro v
      exact ih g' e' v T f h

end E17.Weak.Lift
