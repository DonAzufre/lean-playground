module

public import LeanPlayground.E17.Steer
public import LeanPlayground.E17.LiftOrtho
public import LeanPlayground.E17.LiftSector

/-!
# The conditional state of an entire block for coherent deletion

Bob announces a proposed deletion at every site and two auxiliary
bits per site. Both orientations of every retained edge acquire exactly
the same amplitude. There is no independence assumption about the hits.
-/

@[expose] public noncomputable section
namespace E17.Weak.Lift
open Matrix

variable {d n : ℕ}

def encode (n : ℕ) (i : Fin n × Fin (d+1)) (x : word (d+1) n) : ℝ := u i.2 (symAt n x i.1)

def guessCol (g : Picks d n) (t : Option (Fin n × Fin (d+1))) (y : word (d+1) n) : ℝ :=
  bobCol g t (symAt n y)

private theorem amp_zero (g : Picks d n) (x y : word (d+1) n)
    (h : ¬∀ i, (g i).1 ≠ symAt n y i) :
    steerAmp (encode n) (guessCol g) x y = 0 := by
  simp [steerAmp, guessCol, bobCol, h]

private theorem amp_on_part (hd : 2 ≤ d) (g : Picks d n) (b : Hit n) (x y : word (d+1) n)
    (h : ∀ i, symAt n x i ≠ symAt n y i)
    (h' : ∀ i, (g i).1 ≠ symAt n y i)
    (hb : ∀ i, decide ((g i).1 = symAt n x i) = b i) :
    steerAmp (encode n) (guessCol g) x y = bias g b := by
  simp only [steerAmp, guessCol, bobCol, ite_eq_left h', mul_one, Fintype.sum_prod_type,
    encode, bias]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_dot hd (g i) _ _ (h i) (h' i), hb i]

private theorem mix_entry (hd : 2 ≤ d) (g : Picks d n) (x y : word (d+1) n × word (d+1) n) :
    ((steerAmp (encode n) (guessCol g) x.1 x.2 * steerAmp (encode n) (guessCol g) y.1 y.2 : ℝ) : ℂ) *
      copies (d+1) n x y =
      ∑ b, (factors d b * bias g b ^ 2) • parts n g b x y := by
  let valid (z : word (d+1) n × word (d+1) n) := ∀ i, (g i).1 ≠ symAt n z.2 i
  by_cases hv : valid x ∧ valid y
  · rw [split_parts hd n g x y hv.1 hv.2, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hz : parts n g b x y = 0
    · simp [hz]
    have ht := parts_ne hd n g b x y hz
    have ax := amp_on_part hd g b x.1 x.2 (fun i => (ht i).1) hv.1 (fun i => (ht i).2.2.2.2.1)
    have ay := amp_on_part hd g b y.1 y.2 (fun i => (ht i).2.1) hv.2 (fun i => (ht i).2.2.2.2.2)
    rw [ax, ay]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have hz (b : Hit n) : parts n g b x y = 0 := by
    by_contra h
    have ht := parts_ne hd n g b x y h
    exact hv ⟨fun i => (ht i).2.2.1, fun i => (ht i).2.2.2.1⟩
  rcases not_and_or.mp hv with h | h
  · simp [amp_zero g x.1 x.2 h, hz]
  · simp [amp_zero g y.1 y.2 h, hz]

theorem steer_mix {H : Type} (hd : 2 ≤ d) (T : Bi H) (g : Picks d n) :
    steerFilter (fun i (x : word (d+1) n × H) => encode n i x.1)
      (fun t y => guessCol g t y.1) (par (copies (d+1) n) T) =
      ∑ b, (factors d b * bias g b ^ 2) • par (parts n g b) T := by
  ext x y
  have h := congrArg (fun z : ℂ => z * T (x.1.2,x.2.2) (y.1.2,y.2.2))
    (mix_entry hd g (x.1.1,x.2.1) (y.1.1,y.2.1))
  simp only [Matrix.sum_apply, Matrix.smul_apply, steerFilter, Matrix.of_apply, par]
  simp only [Finset.sum_mul, mul_assoc, smul_mul_assoc] at h
  exact h

end E17.Weak.Lift
