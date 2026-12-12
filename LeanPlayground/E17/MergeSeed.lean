module

public import LeanPlayground.E17.MergeEffect

/-!
# Replacing a perfect Bell bank by a finite protocol

A protocol producing a nearby Bell state can run on one block of copies
without touching the other block. Pulling back the final test bounds the
error of the entire continuation, independently of its size.
-/

@[expose] public noncomputable section
namespace E17.Merge

open Matrix E17.Weak
open scoped ComplexOrder Kronecker

variable {H J O : Type} [Fintype H] [Fintype J] [Fintype O]

/-- Evaluate the second pair of registers of a joint test in state T. -/
private def withState (E : Bi (H × J)) (T : Bi J) : Bi H :=
  Matrix.of fun i j => ∑ a, ∑ b,
    E ((shuffle H J).symm (i,a)) ((shuffle H J).symm (j,b)) * T b a

private theorem withState_psd {E : Bi (H × J)} {T : Bi J}
    (he : E.PosSemidef) (ht : T.PosSemidef) : (withState E T).PosSemidef := by
  classical
  let C : Matrix ((H × H) × (J × J)) (H × H) ℂ :=
    Matrix.of fun x i => if x.1 = i then 1 else 0
  let f (x : (H × H) × (J × J)) := ((shuffle H J).symm x, x.2)
  have eq : withState E T = Cᴴ * (E ⊗ₖ Tᵀ).submatrix f f * C := by
    ext i j
    rw [Matrix.mul_assoc]
    simp [withState, Matrix.mul_apply, C, f, Fintype.sum_prod_type,
      apply_ite (star : ℂ → ℂ), mul_ite, ite_mul]
  rw [eq]
  exact ((kron_psd he ht.transpose).submatrix f).conjTranspose_mul_mul_same C

private theorem withState_trace (E : Bi (H × J)) (T : Bi J) (R : Bi H) :
    (withState E T * R).trace = (E * par R T).trace := by
  have hs (f : (H × J) × (H × J) → ℂ) :
      ∑ i, f i = ∑ i, ∑ a, f ((shuffle H J).symm (i,a)) := by
    rw [← (shuffle H J).symm.sum_comp f, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hs,
    withState, Matrix.of_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun b _ => ?_
  change _ = _ * (R j i * T b a)
  rw [mul_assoc, mul_comm (T b a)]

variable [DecidableEq H] [DecidableEq J] [DecidableEq O]

omit [Fintype H] in
private theorem withState_one {T : Bi J} (ht : T.trace = 1) :
    withState (1 : Bi (H × J)) T = 1 := by
  ext i j
  simp only [withState, Matrix.of_apply, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq]
  by_cases hij : i = j
  · simp [hij]
    exact ht
  · simp [hij]

/-- An independent auxiliary state does not increase the operational distance. -/
theorem testClose_par {R S : Bi H} {δ : ℝ} (hc : testClose R S δ)
    {T : Bi J} (hp : T.PosSemidef) (ht : T.trace = 1) :
    testClose (par R T) (par S T) δ := by
  intro E he he'
  have compl : 1 - withState E T = withState (1-E) T := by
    rw [← withState_one (H := H) ht]
    ext i j
    simp only [withState, Matrix.sub_apply, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
  have h := hc (withState E T) (withState_psd he hp)
    (compl.symm ▸ withState_psd he' hp)
  simpa only [Matrix.mul_sub, Matrix.trace_sub, withState_trace] using h

omit [Fintype H] [DecidableEq O] in
private theorem lift_local {A : Matrix O H ℂ} (ha : Aᴴ * A = 1) (J : Type) [Fintype J]
    [DecidableEq J] :
    (Matrix.kronecker A (1 : Matrix J J ℂ))ᴴ * Matrix.kronecker A (1 : Matrix J J ℂ) = 1 := by
  simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, ha, Matrix.one_kronecker_one]

omit [Fintype O] [Fintype J] [DecidableEq O] [DecidableEq J] in
private theorem par_sum {I : Type} [Fintype I] (X : I → Bi O) (T : Bi J) :
    par (∑ i, X i) T = ∑ i, par (X i) T := by
  ext x y
  simp only [par, Matrix.of_apply, Matrix.sum_apply, Finset.sum_mul]

variable {k : ℕ} {s : ℝ} {R : Bi H} {S : Bi O} {T : Bi J}

private theorem run_effect (h : Run O R S) (E : Bi (O × J))
    (next : ∀ U : Bi O, Score k (par U T) ((2:ℝ)^k * (E * par U T).trace.re)) :
    Score k (par R T) ((2:ℝ)^k * (E * par S T).trace.re) := by
  induction h with
  | done R e =>
    apply Score.localMap (lift_local (relabel_complete e) J) (lift_local (relabel_complete e) J)
    rw [act_par, show act 1 1 T = T by simp [act, Matrix.kronecker]]
    exact next _
  | @round H K I L _ _ _ _ _ _ R A B S ha hb _ ih =>
    simp only [par_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
    apply Score.round (s := fun i j => (2:ℝ)^k * (E * par (S i j) T).trace.re)
      (ha.parId J) (fun i => (hb i).parId J)
    intro i j
    rw [act_par, show act 1 1 T = T by simp [act, Matrix.kronecker]]
    exact ih i j

/-- Execute the first protocol while leaving the other input untouched,
then run a fixed continuation on their joint output. -/
theorem run_par (h : Run O R S) (next : Score k (par S T) s) :
    Score k (par R T) s := by
  obtain ⟨E, _, _, rfl, he⟩ := effect next
  exact run_effect h E (fun _ => he _)

/-- The inverse local unitaries turn a standard Bell projector back into
the binary singlets consumed by an assisted protocol. -/
private theorem bank_inverse {m : ℕ} (h : Score k (par (copies 2 m) T) s) :
    Score k (par (bellProj (Out m)) T) s := by
  let e : Out m ≃ word 2 m :=
    Fintype.equivOfCardEq ((Fintype.card_fin _).trans (word_card 2 m).symm)
  suffices h' : Score k (par (bellProj (word 2 m)) T) s by
    apply Score.reindex (Equiv.prodCongr e (Equiv.refl J)) _ h'
    intro x y
    change bellProj (Out m) (e.symm x.1.1, e.symm x.2.1)
      (e.symm y.1.1, e.symm y.2.1) * T (x.1.2,x.2.2) (y.1.2,y.2.2) = _
    simp only [par, Matrix.of_apply, bellProj, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
      bellVector, word_card, Out, Fintype.card_fin, EmbeddingLike.apply_eq_iff_eq]
  obtain ⟨A, B, ha, hb, he⟩ := bank_witness m
  have ha' : Aᴴᴴ * Aᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose, mul_eq_one_comm, ha]
  have hb' : Bᴴᴴ * Bᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose, mul_eq_one_comm, hb]
  apply Score.localMap (lift_local ha' J) (lift_local hb' J)
  rw [act_par, ← he, act_act, ha, hb, show act 1 1 T = T by simp [act, Matrix.kronecker]]
  simpa [act, Matrix.kronecker] using h

/-- Use the first N copies to supply m approximate Bell pairs for a
protocol on the last n copies. All transcript probabilities are included. -/
theorem seed {d N n m l : ℕ} (hd : 2 ≤ d) {ε s : ℝ} (he : 0 < ε)
    (seed : block d N m ((ε/8)^2)) (assist : Score l (par (copies 2 m) (copies d n)) s)
    (hs : (2:ℝ)^l * (1-ε/2) ≤ s) : block d (N+n) l ε := by
  obtain ⟨S, hr, hc⟩ := seed.to_prepares hd
  rw [Real.sqrt_sq (by positivity)] at hc
  obtain ⟨hp, ht⟩ := copies_state hd n
  obtain ⟨t, ht, h⟩ := score_close (bank_inverse assist) (testClose_par hc hp ht)
  refine ⟨t, (score_split _ _ _).mpr (run_par hr ht), ?_⟩
  linarith only [hs, (abs_le.mp h).1, show 0 ≤ (2:ℝ)^l * ε by positivity]

end E17.Merge
