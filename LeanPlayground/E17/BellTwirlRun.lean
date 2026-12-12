module

public import LeanPlayground.E17.BellTwirl
public import LeanPlayground.E17.BoxRun

/-!
# Appending a finite Bell twirl to a complete protocol

Each leaf first relabels its output as before. The parties then perform
one additional round of correlated local unitaries. Linearity permits
summing the resulting branches, including when the first instrument
is required to have coordinate-box support.
-/

@[expose] public noncomputable section
namespace E17
open Matrix

/-- Alice samples the unitary through her complete instrument, and Bob acts
with its conjugate after hearing her outcome. -/
private theorem run_average {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [Nonempty I]
    (R : Bi H) (U : I → Matrix H H ℂ) (hu : ∀ i, (U i)ᴴ * U i = 1) :
    Run H R ((Fintype.card I : ℝ)⁻¹ • ∑ i, act (U i) ((U i).map (star : ℂ → ℂ)) R) := by
  let c := (Fintype.card I : ℝ)
  have hc : 0 < c := Nat.cast_pos.mpr Fintype.card_pos
  let r := Real.sqrt (c⁻¹)
  have hr : r*r = c⁻¹ := Real.mul_self_sqrt (by positivity)
  let A := fun i => r • U i
  let B := fun i (_ : Unit) => (U i).map (star : ℂ → ℂ)
  have ha : Complete A := by
    simp only [A, Complete, Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hr, hu, Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hb (i : I) : Complete (B i) := ((complete_single _).mpr (hu i)).conj
  have branch (i : I) (j : Unit) :
      Run H (act (A i) (B i j) R) (c⁻¹ • act (U i) (B i j) R) := by
    have he : act (A i) (B i j) R = c⁻¹ • act (U i) (B i j) R := by
      simp only [act, A, Matrix.kronecker, Matrix.smul_kronecker, Matrix.conjTranspose_smul,
        star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hr]
    rw [he]
    generalize c⁻¹ • act (U i) (B i j) R = T
    convert Run.done T (Equiv.refl H) using 1
    ext
    simp only [relabel_act, Equiv.refl_symm, Equiv.refl_apply]
  simpa only [Fintype.sum_unique, ← Finset.smul_sum, c, B] using Run.round ha hb branch

/-- The finite Bell twirl can be performed after any complete protocol. -/
theorem Run.twirl {H : Type} [Fintype H] [DecidableEq H] {R : Bi H} {k : ℕ}
    {S : Bi (Out k)} (h : Run (Out k) R S) : Run (Out k) R (bellTwirl S) := by
  induction h with
  | done R e =>
    let T := act (relabel e) (relabel e) R
    have ht : Run (Out k) T (bellTwirl T) :=
      run_average T Box.signedShift Box.shift_unit
    have hc := (complete_single (relabel e)).mpr (relabel_complete e)
    simpa only [Fintype.sum_unique] using
      Run.round (S := fun _ _ => bellTwirl T) hc (fun _ => hc) (fun _ _ => ht)
  | @round _ _ _ _ _ _ _ _ _ _ _ _ _ S ha hb _ ih =>
    simp only [bellTwirl_sum]
    exact Run.round (S := fun i l => bellTwirl (S i l)) ha hb ih

/-- The additional round leaves the initial instrument and its support intact. -/
theorem Box.FrontRun.twirl {d c n k : ℕ} {S : Bi (Out k)} (h : Box.FrontRun d c n k S) :
    Box.FrontRun d c n k (bellTwirl S) := by
  obtain ⟨J,I,L,_,_,_,_,A,B,T,ha,hb,hf,ht,rfl⟩ := h
  refine ⟨J,I,L,_,_,_,_,A,B,fun i l => bellTwirl (T i l),ha,hb,hf,
    fun i l => (ht i l).twirl, ?_⟩
  simp only [bellTwirl_sum]

end E17
