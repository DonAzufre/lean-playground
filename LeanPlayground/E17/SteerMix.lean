module

public import LeanPlayground.E17.Steer
public import LeanPlayground.E17.SteerOrtho
public import LeanPlayground.E17.SteerSector

/-!
# The conditional state of an entire qutrit block

Bob announces a proposed pair of symbols at every site and an auxiliary
bit per site. Both orientations of every retained edge acquire exactly
the same amplitude. There is no independence assumption about the hits.
-/

@[expose] public noncomputable section
namespace E17.Weak
open Matrix

variable {n : ℕ}

def encode (n : ℕ) (i : Fin n × Fin 3) (x : word 3 n) : ℝ := u i.2 (symAt n x i.1)

def guessCol (g : Guess n) (t : Option (Fin n × Fin 3)) (y : word 3 n) : ℝ :=
  bobCol g t (symAt n y)

private theorem amp_zero (g : Guess n) (x y : word 3 n)
    (h : ¬∀ i, (g i).1 ≠ symAt n y i) :
    steerAmp (encode n) (guessCol g) x y = 0 := by
  simp [steerAmp, guessCol, bobCol, h]

private theorem amp_on_part (g : Guess n) (b : Hit n) (x y : word 3 n)
    (h : ∀ i, symAt n x i ≠ symAt n y i)
    (h' : ∀ i, (g i).1 ≠ symAt n y i)
    (hb : ∀ i, decide ((g i).1 = symAt n x i) = b i) :
    steerAmp (encode n) (guessCol g) x y = tilt g b := by
  simp only [steerAmp, guessCol, bobCol, ite_eq_left h', mul_one, Fintype.sum_prod_type,
    encode, tilt]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D_dot (g i) _ _ (h i) (h' i), hb i]

private theorem mix_entry (g : Guess n) (x y : word 3 n × word 3 n) :
    ((steerAmp (encode n) (guessCol g) x.1 x.2 * steerAmp (encode n) (guessCol g) y.1 y.2 : ℝ) : ℂ) *
      copies 3 n x y =
      ∑ b, ((1/3:ℝ)^n * tilt g b ^ 2) • parts n g b x y := by
  let valid (z : word 3 n × word 3 n) := ∀ i, (g i).1 ≠ symAt n z.2 i
  by_cases hv : valid x ∧ valid y
  · rw [split_parts n g x y hv.1 hv.2, Finset.smul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hz : parts n g b x y = 0
    · simp [hz]
    have ht := parts_ne n g b x y hz
    have ax := amp_on_part g b x.1 x.2 (fun i => (ht i).1) hv.1 (fun i => (ht i).2.2.2.2.1)
    have ay := amp_on_part g b y.1 y.2 (fun i => (ht i).2.1) hv.2 (fun i => (ht i).2.2.2.2.2)
    rw [ax, ay]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have hz (b : Hit n) : parts n g b x y = 0 := by
    by_contra h
    have ht := parts_ne n g b x y h
    exact hv ⟨fun i => (ht i).2.2.1, fun i => (ht i).2.2.2.1⟩
  rcases not_and_or.mp hv with h | h
  · simp [amp_zero g x.1 x.2 h, hz]
  · simp [amp_zero g y.1 y.2 h, hz]

theorem steer_mix {H : Type} (T : Bi H) (g : Guess n) :
    steerFilter (fun i (x : word 3 n × H) => encode n i x.1)
      (fun t y => guessCol g t y.1) (par (copies 3 n) T) =
      ∑ b, ((1/3:ℝ)^n * tilt g b ^ 2) • par (parts n g b) T := by
  ext x y
  have h := congrArg (fun z : ℂ => z * T (x.1.2,x.2.2) (y.1.2,y.2.2))
    (mix_entry g (x.1.1,x.2.1) (y.1.1,y.2.1))
  simp only [Matrix.sum_apply, Matrix.smul_apply, steerFilter, Matrix.of_apply, par]
  simp only [Finset.sum_mul, mul_assoc, smul_mul_assoc] at h
  exact h

end E17.Weak
