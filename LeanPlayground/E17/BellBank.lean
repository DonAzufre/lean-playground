module

public import LeanPlayground.E17.ProductTensor
public import LeanPlayground.E17.Results

/-!
# Reordering registers and using a bank of Bell pairs

Local permutations preserve the available score. Splitting a block of
copies exposes a chosen supply of pairs for the next local instrument.
-/

@[expose] public noncomputable section

namespace E17.Weak

open Matrix
open scoped ComplexOrder

variable {H J K : Type} [Fintype H] [Fintype J] [Fintype K]
    [DecidableEq H] [DecidableEq J] [DecidableEq K]
    {k l m n : ℕ} {s : ℝ}

/-- Permuting local basis labels on both sides does not change the score. -/
theorem score_relabel {R : Bi H} {S : Bi J} (e : H ≃ J)
    (he : act (relabel e) (relabel e) R = S) : Score k R s ↔ Score k S s := by
  have h (x y : J × J) : R (e.symm x.1,e.symm x.2) (e.symm y.1,e.symm y.2) = S x y := by
    rw [← he, relabel_act]
  refine ⟨?_, Score.reindex e h⟩
  apply Score.reindex e.symm
  intro x y
  simpa using (h (e x.1,e x.2) (e y.1,e y.2)).symm

theorem score_assoc (R : Bi H) (S : Bi J) (T : Bi K) :
    Score k (par (par R S) T) s ↔ Score k (par R (par S T)) s := by
  apply score_relabel (Equiv.prodAssoc H J K)
  ext x y
  rw [relabel_act]
  exact mul_assoc _ _ _

theorem score_swap (R : Bi H) (S : Bi J) :
    Score k (par R S) s ↔ Score k (par S R) s := by
  apply score_relabel (Equiv.prodComm H J)
  ext x y
  rw [relabel_act]
  exact mul_comm _ _

theorem score_move (R : Bi H) (S : Bi J) (T : Bi K) :
    Score k (par R (par S T)) s ↔ Score k (par S (par R T)) s := by
  apply score_relabel ((Equiv.prodAssoc H J K).symm.trans
    ((Equiv.prodCongr (Equiv.prodComm H J) (Equiv.refl K)).trans (Equiv.prodAssoc J H K)))
  ext x y
  rw [relabel_act]
  exact mul_left_comm _ _ _

theorem score_unit (T : Bi H) :
    Score k (par trivialPair T) s ↔ Score k T s := by
  apply score_relabel (Equiv.punitProd H)
  ext x y
  rw [relabel_act]
  exact one_mul _

theorem score_unit_right (T : Bi H) :
    Score k (par T trivialPair) s ↔ Score k T s :=
  (score_swap _ _).trans (score_unit T)

theorem score_split (d n m : ℕ) :
    Score k (copies d (n+m)) s ↔ Score k (par (copies d n) (copies d m)) s := by
  obtain ⟨e, he⟩ := copies_split d n m
  exact score_relabel e he

theorem score_split_left (d n m : ℕ) (T : Bi H) :
    Score k (par (copies d (n+m)) T) s ↔
      Score k (par (par (copies d n) (copies d m)) T) s := by
  obtain ⟨e, he⟩ := copies_split d n m
  apply score_relabel (Equiv.prodCongr e (Equiv.refl H))
  rw [← he]
  ext x y
  simp only [relabel_act, par, Matrix.of_apply]
  rfl

theorem score_split_right (d n m : ℕ) (T : Bi H) :
    Score k (par T (copies d (n+m))) s ↔
      Score k (par T (par (copies d n) (copies d m))) s :=
  (score_swap _ _).trans ((score_split_left d n m T).trans (score_swap _ _))

/-- Keep the requested pairs and discard any excess supply. -/
theorem bank_score (hkm : k ≤ m) : Score k (copies 2 m) ((2:ℝ)^k) := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hkm
  rw [hb, Nat.add_comm, score_split]
  have hv := copies_state (d := 2) (by decide) b
  have h := (bell_score k).discard _ hv.1.isHermitian
  rwa [hv.2, Complex.one_re, one_mul] at h

private def turn : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then 0 else if i = 0 then 1 else -1

private theorem turn_unitary : turnᴴ * turn = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [turn, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

private theorem one_bell :
    act 1 turn (rho 2) = bellProj (Fin 2) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [bellProj, bellVector, act, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Matrix.kronecker, Matrix.one_apply, turn, rho, wedge,
      Complex.real_smul, vecMulVec]

private theorem bell_par (H J : Type) [Fintype H] [Fintype J] [DecidableEq H] [DecidableEq J] :
    par (bellProj H) (bellProj J) = bellProj (H × J) := by
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩
  simp only [par, Matrix.of_apply, bellProj, Matrix.smul_apply, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_natCast, vecMulVec_apply, Pi.star_apply, bellVector,
    Fintype.card_prod, Nat.cast_mul, Prod.mk.injEq]
  by_cases ha : a = c <;> by_cases hb : b = d <;> by_cases he : e = g <;>
    by_cases hf : f = h <;> simp [ha, hb, he, hf, mul_comm]

/-- Turning the singlets on Bob's side gives the standard Bell projector
on the register of binary words. -/
theorem bank_witness (k : ℕ) :
    ∃ A B : Matrix (word 2 k) (word 2 k) ℂ,
      Aᴴ * A = 1 ∧ Bᴴ * B = 1 ∧ act A B (copies 2 k) = bellProj (word 2 k) := by
  induction k with
  | zero =>
    change ∃ A B : Matrix Unit Unit ℂ,
      Aᴴ * A = 1 ∧ Bᴴ * B = 1 ∧ act A B trivialPair = bellProj Unit
    refine ⟨1, 1, by simp, by simp, ?_⟩
    ext ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
    simp [trivialPair, act, Matrix.kronecker, bellProj, bellVector, vecMulVec]
  | succ k ih =>
    obtain ⟨A,B,ha,hb,he⟩ := ih
    change ∃ U V : Matrix (Fin 2 × word 2 k) (Fin 2 × word 2 k) ℂ,
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ act U V (par (rho 2) (copies 2 k)) =
        bellProj (Fin 2 × word 2 k)
    refine ⟨Matrix.kronecker (1 : Matrix (Fin 2) (Fin 2) ℂ) A, Matrix.kronecker turn B,
      ?_, ?_, ?_⟩
    · simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        Matrix.conjTranspose_one, Matrix.one_mul, ha, Matrix.one_kronecker_one]
    · simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        turn_unitary, hb, Matrix.one_kronecker_one]
    · rw [act_par, one_bell, he, bell_par]

theorem bank_convert_card (J : Type) [Fintype J] [DecidableEq J]
    {T : Bi H} (hj : Fintype.card J = 2^k)
    (h : Score l (par (bellProj J) T) s) :
    Score l (par (copies 2 k) T) s := by
  obtain ⟨A,B,ha,hb,he⟩ := bank_witness k
  have hf {F : Matrix (word 2 k) (word 2 k) ℂ} (hh : Fᴴ * F = 1) :
      (Matrix.kronecker F (1 : Matrix H H ℂ))ᴴ * Matrix.kronecker F (1 : Matrix H H ℂ) = 1 := by
    simp only [Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, Matrix.one_mul, hh, Matrix.one_kronecker_one]
  apply Score.localMap (hf ha) (hf hb)
  rw [act_par, he, show act 1 1 T = T by simp [act, Matrix.kronecker]]
  let e : word 2 k ≃ J := Fintype.equivOfCardEq ((word_card 2 k).trans hj.symm)
  apply Score.reindex (Equiv.prodCongr e (Equiv.refl H)) _ h
  intro x y
  change bellProj (word 2 k) (e.symm x.1.1, e.symm x.2.1)
      (e.symm y.1.1, e.symm y.2.1) * T (x.1.2,x.2.2) (y.1.2,y.2.2) = _
  simp only [par, Matrix.of_apply, bellProj, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
    bellVector, word_card, hj, EmbeddingLike.apply_eq_iff_eq]

theorem bank_convert {T : Bi H} (hn : n+1 = 2^k)
    (h : Score l (par (bellProj (Option (Fin n))) T) s) :
    Score l (par (copies 2 k) T) s :=
  bank_convert_card (Option (Fin n)) (by simpa using hn) h

end E17.Weak
