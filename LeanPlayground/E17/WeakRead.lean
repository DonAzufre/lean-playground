module

public import LeanPlayground.E17.WeakDefs
public import LeanPlayground.E17.BellBank

/-!
# Reading the selected bit on every pair

The hidden sector labels are never made available to the protocol.
Every continuation acts on a whole mixture with an updated weight function.
Equal observed bits leave a singlet. On unequal outcomes the remaining
local bits are measured and the two outcomes enter the next mixture.
-/

@[expose] public noncomputable section
namespace E17.Weak
open Matrix
open scoped Kronecker

variable {X H J : Type} [Fintype X] [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]
  {k : ℕ}

omit [DecidableEq H] [Fintype J] [DecidableEq J] in
theorem act_mix (A B : Matrix J H ℂ) (w : X → ℝ) (R : X → Bi H) :
    act A B (∑ i, w i • R i) = ∑ i, w i • act A B (R i) := by
  simp only [act, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]

private theorem act_first (A B : Matrix (Fin 2) (Fin 4) ℂ) (e : X → Fin 3)
    (w : X → ℝ) (R : X → Bi H) :
    act (Matrix.kronecker A (1 : Matrix H H ℂ)) (Matrix.kronecker B (1 : Matrix H H ℂ))
        (∑ i, w i • par (sector (e i)) (R i)) =
      ∑ i, w i • par (act A B (sector (e i))) (R i) := by
  have he (T : Bi H) : act 1 1 T = T := by simp [act, Matrix.kronecker]
  rw [act_mix]
  exact Finset.sum_congr rfl fun i _ => by rw [act_par, he]

private def loss (b j l : Bool) (e : Fin 3) (a c : Fin 2) : ℝ :=
  (act (readBit b j) (readBit b l) (sector e) (a,c) (a,c)).re

private theorem read_different (b j l : Bool) (e : X → Fin 3)
    (w : X → ℝ) (R : X → Bi H) (s : X → ℝ)
    (next : ∀ v : X → ℝ, Score k (∑ i, v i • R i) (∑ i, v i * s i)) :
    Score k (∑ i, w i • par (act (readBit b j) (readBit b l) (sector (e i))) (R i))
      (∑ a, ∑ c, ∑ i, (w i * loss b j l (e i) a c) * s i) := by
  apply Score.round (A := dropLeft H) (B := fun _ => dropLeft H)
    (s := fun a c => ∑ i, (w i * loss b j l (e i) a c) * s i)
    (drop_complete (Fin 2) H) (fun _ => drop_complete (Fin 2) H)
  intro a c
  rw [act_mix]
  have he (i : X) : w i • act (dropLeft H a) (dropLeft H c)
        (par (act (readBit b j) (readBit b l) (sector (e i))) (R i)) =
      (w i * loss b j l (e i) a c) • R i := by
    rw [drop_act, mul_smul, ← Complex.coe_smul (loss b j l (e i) a c), loss, read_fail_real]
  simp_rw [he]
  exact next _

private def keep (b : Bool) (e : Fin 3) : ℝ := if wins b e then 1/2 else 0

private theorem read_head (b : Bool) (e : X → Fin 3) (w : X → ℝ) (R : X → Bi H)
    (s t : X → ℝ)
    (yes : ∀ v : X → ℝ, Score k (par (rho 2) (∑ i, v i • R i)) (∑ i, v i * s i))
    (no : ∀ v : X → ℝ, Score k (∑ i, v i • R i) (∑ i, v i * t i)) :
    Score k (∑ i, w i • par (sector (e i)) (R i))
      (∑ i, w i * (if wins b (e i) then s i else t i)) := by
  let f (j l : Bool) : ℝ := if j = l then ∑ i, (w i * keep b (e i)) * s i
    else ∑ a, ∑ c, ∑ i, (w i * loss b j l (e i) a c) * t i
  have ff (j l : Bool) (h : j ≠ l) : f j l =
      ∑ i, (w i * (if wins b (e i) then 0 else 1/2)) * t i := by
    unfold f
    rw [ite_eq_right h, Finset.sum_comm_cycle]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← Finset.sum_mul, ← Finset.mul_sum, loss, read_fail b j l _ h]
  have hf : (∑ i, w i * (if wins b (e i) then s i else t i)) = ∑ j, ∑ l, f j l := by
    simp only [Fintype.sum_bool, ff true false (by decide), ff false true (by decide)]
    simp only [f, ite_true, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold keep
    split <;> ring
  rw [hf]
  apply Score.round (s := f)
    (A := fun j => Matrix.kronecker (readBit b j) (1 : Matrix H H ℂ))
    (B := fun _ l => Matrix.kronecker (readBit b l) (1 : Matrix H H ℂ))
    ((read_complete b).parId H) (fun _ => (read_complete b).parId H)
  intro j l
  rw [act_first]
  unfold f
  split
  next h =>
    subst l
    have eq : (∑ i, w i • par (act (readBit b j) (readBit b j) (sector (e i))) (R i)) =
        par (rho 2) (∑ i, (w i * keep b (e i)) • R i) := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.smul_apply, par, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [read_same]
      unfold keep
      split <;> simp [Complex.real_smul]; ring
    rw [eq]
    exact yes _
  next _ => exact read_different b j l e w R t no


/-- A product of sectors, indexed by the bit differences in the hidden
unordered edges. -/
def sectors : (n : ℕ) → (Fin n → Fin 3) → Bi (word 4 n)
  | 0, _ => trivialPair
  | n+1, e => par (sector (e 0)) (sectors n (fun i => e i.succ))

private theorem count_tail {n : ℕ} (g : Fin (n+1) → Bool) (e : Fin (n+1) → Fin 3) :
    count g e = if wins (g 0) (e 0) then
      count (fun i : Fin n => g i.succ) (fun i => e i.succ) + 1
      else count (fun i : Fin n => g i.succ) (fun i => e i.succ) := by
  unfold count
  rw [Fin.sum_univ_succ]
  split <;> simp [Nat.add_comm]

omit [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J] in
private theorem mix_par (w : X → ℝ) (R : X → Bi H) (T : Bi J) :
    par T (∑ i, w i • R i) = ∑ i, w i • par T (R i) := by
  ext x y
  simp [par, Matrix.sum_apply, Finset.mul_sum, Complex.real_smul, mul_left_comm]

/-- The protocol follows g and the observed local bit pairs only.
Its score is a linear function of all the sector weights at once. -/
theorem read_all (n : ℕ) (g : Fin n → Bool) (e : X → Fin n → Fin 3)
    (w : X → ℝ) (T : Bi H) (f : ℕ → ℝ)
    (h : ∀ m, Score k (par (copies 2 m) T) (f m)) :
    Score k (∑ i, w i • par (sectors n (e i)) T) (∑ i, w i * f (count g (e i))) := by
  induction n generalizing H f w with
  | zero =>
    have h0 : Score k (par trivialPair T) (f 0) := h 0
    simp only [count, Fin.sum_univ_zero]
    have hz := h0.scale (∑ i, w i)
    rw [Finset.sum_smul, Finset.sum_mul] at hz
    exact hz
  | succ n ih =>
    let g' (j : Fin n) := g j.succ
    let e' (i : X) (j : Fin n) := e i j.succ
    let S (i : X) := sectors n (e' i)
    let R (i : X) := par (S i) T
    have hx : (∑ i, w i * f (count g (e i))) =
        ∑ i, w i * (if wins (g 0) (e i 0) then f (count g' (e' i) + 1)
          else f (count g' (e' i))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [count_tail, apply_ite f]
    rw [hx]
    let src := ∑ i, w i • par (sector (e i 0)) (R i)
    suffices Score k src (∑ i, w i * (if wins (g 0) (e i 0) then
        f (count g' (e' i) + 1) else f (count g' (e' i)))) by
      change Score k (∑ i, w i • par (par (sector (e i 0)) (S i)) T) _
      apply Score.reindex (Equiv.prodAssoc (Fin 4) (word 4 n) H) _ this
      intro x y
      simp only [src, Matrix.sum_apply, Matrix.smul_apply]
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      exact mul_assoc _ _ _
    apply read_head (g 0) (fun i => e i 0) w R (fun i => f (count g' (e' i) + 1))
      (fun i => f (count g' (e' i)))
    · intro v
      have ht (m : ℕ) : Score k (par (copies 2 m) (par (rho 2) T)) (f (m+1)) :=
        (score_move _ _ _).mp ((score_assoc _ _ _).mp (h (m+1)))
      have hi := ih g' e' v (par (rho 2) T) (fun m => f (m+1)) ht
      rw [mix_par]
      let p : Fin 2 × (word 4 n) × H ≃ (word 4 n) × Fin 2 × H :=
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

end E17.Weak
