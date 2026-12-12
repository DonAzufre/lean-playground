module

public import LeanPlayground.E17.BellBank
public import LeanPlayground.E17.Deletion

/-!
# Deterministic conversion to a smaller Bell register

Alice announces a deleted coordinate. On a maximally entangled input
Bob's test for the complementary subspace succeeds with certainty.
Repeating this instrument realizes every smaller positive rank.
-/

@[expose] public noncomputable section
namespace E17.Weak.Lift

open Matrix
open scoped ComplexOrder

variable {H : Type} [Fintype H] [DecidableEq H] {T : Bi H} {k l d : ℕ} {s : ℝ}

private theorem bell_keep (i : Fin (d+1)) :
    act (alice i) (bob i true) (bellProj (Fin (d+1))) =
      ((d:ℝ)+1)⁻¹ • bellProj (Fin d) := by
  have he (R : Bi (Fin (d+1))) :
      act (alice i) (bob i true) R = (d:ℝ)⁻¹ • act (bob i true) (bob i true) R := by
    simp only [act, alice, Matrix.kronecker, Matrix.smul_kronecker, Matrix.conjTranspose_smul,
      star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
  rw [he]
  ext ⟨a,b⟩ ⟨c,e⟩
  simp [act, Matrix.mul_apply, Fintype.sum_prod_type, bob, ite_mul, mul_ite,
    apply_ite (star : ℂ → ℂ), bellProj, bellVector, vecMulVec, Complex.real_smul]
  simp only [mul_comm ((d:ℂ)⁻¹)]

private theorem bell_step (hd : 2 ≤ d)
    (h : Score l (par (bellProj (Fin d)) T) s) :
    Score l (par (bellProj (Fin (d+1))) T) s := by
  let f (_ : Fin (d+1)) (j : Bool) : ℝ := if j then ((d:ℝ)+1)⁻¹ * s else 0
  have he : s = ∑ i, ∑ j, f i j := by
    simp [f, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity : (d:ℝ)+1 ≠ 0)]
  have ha : Complete (@alice d) := alice_complete hd
  have hb (i : Fin (d+1)) : Complete (bob i) := bob_complete hd i
  rw [he]
  apply Score.round (s := f) (B := fun i j => Matrix.kronecker (bob i j) (1 : Matrix H H ℂ))
    (ha.parId H) (fun i => (hb i).parId H)
  intro i j
  cases j with
  | false => exact .giveUp _
  | true =>
    rw [act_par, bell_keep, show act 1 1 T = T by simp [act, Matrix.kronecker]]
    have hs (x : ℝ) : par (x • bellProj (Fin d)) T = x • par (bellProj (Fin d)) T := by
      ext u v
      simp only [par, Matrix.of_apply, Matrix.smul_apply, smul_mul_assoc]
    rw [hs]
    exact h.scale _

private theorem bell_reindex {J K : Type} [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] (he : Fintype.card K = Fintype.card J)
    (h : Score l (par (bellProj J) T) s) : Score l (par (bellProj K) T) s := by
  let e : K ≃ J := Fintype.equivOfCardEq he
  apply Score.reindex (Equiv.prodCongr e (Equiv.refl H)) _ h
  intro x y
  change bellProj K (e.symm x.1.1, e.symm x.2.1)
      (e.symm y.1.1, e.symm y.2.1) * T (x.1.2,x.2.2) (y.1.2,y.2.2) = _
  simp only [par, Matrix.of_apply, bellProj, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
    bellVector, he, EmbeddingLike.apply_eq_iff_eq]

/-- A bank of `k` singlets provides any desired Bell rank at most `2^k`. -/
theorem bank_convert_le (J : Type) [Fintype J] [DecidableEq J] [Nonempty J] {T : Bi H}
    (hj : Fintype.card J ≤ 2^k) (h : Score l (par (bellProj J) T) s) :
    Score l (par (copies 2 k) T) s := by
  by_cases hd : 2 ≤ Fintype.card J
  · apply bank_convert_card (Fin (2^k)) (Fintype.card_fin _)
    generalize 2^k = N at hj ⊢
    induction hj with
    | refl => exact bell_reindex (Fintype.card_fin _) h
    | @step d hle ih => exact bell_step (hd.trans hle) ih
  · have hc : Fintype.card Unit = Fintype.card J := by
      have hh : 0 < Fintype.card J := Fintype.card_pos
      simp
      omega
    have ht := bell_reindex hc h
    have he : bellProj Unit = trivialPair := by
      ext ⟨⟨⟩,⟨⟩⟩ ⟨⟨⟩,⟨⟩⟩
      simp [bellProj, trivialPair, bellVector, vecMulVec]
    rw [he, score_unit] at ht
    have hv := copies_state (d := 2) (by decide) k
    have hu := ht.discard _ hv.1.isHermitian
    rwa [hv.2, Complex.one_re, one_mul] at hu

end E17.Weak.Lift
