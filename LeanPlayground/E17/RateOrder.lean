module

public import LeanPlayground.E17.MergeEffect
public import LeanPlayground.E17.DistanceRate

/-!
# Increasing the dimension cannot increase the unscaled rate

The state at dimension d+1 is an average of isometric images of the
state at dimension d, one for each omitted basis vector. For a fixed
protocol the Bell score is linear, so one of these images does at least
as well as the average. We replace one input at a time with the other
registers left untouched.
-/

@[expose] public noncomputable section
namespace E17
open Matrix Filter Weak

variable {d k n : ℕ} {s : ℝ}

private def insertAt (i : Fin (d+1)) : Matrix (Fin (d+1)) (Fin d) ℂ :=
  (bob i true)ᴴ

private theorem insertAt_iso (i : Fin (d+1)) : (insertAt i)ᴴ * insertAt i = 1 := by
  ext a b
  simp [insertAt, bob, Matrix.mul_apply, Matrix.one_apply, mul_ite,
    apply_ite (star : ℂ → ℂ)]

private theorem inserted_entry (i : Fin (d+1)) (x y : Fin (d+1) × Fin (d+1)) :
    act (insertAt i) (insertAt i) (rho d) x y =
      if i = x.1 ∨ i = x.2 then 0 else ((d:ℂ)*(d-1))⁻¹ * wedge (d+1) x y := by
  rcases x with ⟨a,b⟩
  by_cases ha : i = a
  · subst a
    simp [insertAt, bob, act, Matrix.mul_apply, Fin.succAbove_ne]
  by_cases hb : i = b
  · subst b
    simp [insertAt, bob, act, Matrix.mul_apply, Fin.succAbove_ne]
  obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm ha)
  obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hb)
  rcases y with ⟨a,b⟩
  by_cases hc : i = a
  · subst a
    simp [insertAt, bob, act, wedge, Matrix.mul_apply, Fin.succAbove_ne]
  by_cases he : i = b
  · subst b
    simp [insertAt, bob, act, wedge, Matrix.mul_apply, Fin.succAbove_ne]
  obtain ⟨w,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm hc)
  obtain ⟨z,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm he)
  simp [insertAt, bob, act, Matrix.mul_apply, Fintype.sum_prod_type, rho, wedge,
    ha, hb, ite_mul, mul_ite, apply_ite (star : ℂ → ℂ)]

/-- For each nonzero row of the wedge, precisely two omitted coordinates
annihilate it and the other d−1 embeddings retain it. -/
private theorem inserted_sum (hd : 2 ≤ d) :
    ∑ i : Fin (d+1), act (insertAt i) (insertAt i) (rho d) =
      ∑ _ : Fin (d+1), rho (d+1) := by
  have hd0 : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : (d:ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))
  have hd2 : (d:ℂ)+1 ≠ 0 := by exact_mod_cast (show d+1 ≠ 0 by omega)
  ext x y
  let z := ((d:ℂ)*(d-1))⁻¹ * wedge (d+1) x y
  have h (i : Fin (d+1)) : act (insertAt i) (insertAt i) (rho d) x y =
      z - (if i = x.1 then z else 0) - (if i = x.2 then z else 0) := by
    rw [inserted_entry]
    by_cases hx : i = x.1
    · by_cases hy : i = x.2
      · have hz : z = 0 := by simp [z, wedge, ← hx, ← hy, and_comm]
        simp [hx, hz]
      · simp [hx, hx.symm ▸ hy]
    · simp only [hx, false_or, ite_false, sub_zero]
      split <;> simp [z]
  rw [Matrix.sum_apply, Matrix.sum_apply]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [z, rho, Matrix.smul_apply,
    smul_eq_mul, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  field_simp
  ring

variable {H : Type} [Fintype H] [DecidableEq H]

private theorem score_insert (hd : 2 ≤ d) {T : Bi H}
    (h : Score k (par (rho (d+1)) T) s) :
    ∃ t, s ≤ t ∧ Score k (par (rho d) T) t := by
  let R (i : Fin (d+1)) := par (act (insertAt i) (insertAt i) (rho d)) T
  have he : ∑ i, R i = ∑ _ : Fin (d+1), par (rho (d+1)) T := by
    ext x y
    have hs := congrArg (fun A : Bi (Fin (d+1)) =>
      A (x.1.1, x.2.1) (y.1.1, y.2.1)) (inserted_sum hd)
    simp only [Matrix.sum_apply] at hs
    simp only [R, Matrix.sum_apply, par, Matrix.of_apply, ← Finset.sum_mul, hs]
  obtain ⟨E, _, _, rfl, ht⟩ := Merge.effect h
  have hv : (∑ _ : Fin (d+1), (2:ℝ)^k * (E * par (rho (d+1)) T).trace.re) =
      ∑ i, (2:ℝ)^k * (E * R i).trace.re := by
    simp only [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, he]
  obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hv.le
  let V := Matrix.kronecker (insertAt i) (1 : Matrix H H ℂ)
  have hiso : Vᴴ * V = 1 := by
    simp only [V, Matrix.kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      insertAt_iso, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_kronecker_one]
  refine ⟨_, hi, Score.localMap hiso hiso ?_⟩
  unfold V
  rw [act_par, show act (1 : Matrix H H ℂ) (1 : Matrix H H ℂ) T = T by
    simp [act, Matrix.kronecker]]
  exact ht (R i)

private theorem score_insert_all (hd : 2 ≤ d) (n : ℕ) {T : Bi H}
    (h : Score k (par (copies (d+1) n) T) s) :
    ∃ t, s ≤ t ∧ Score k (par (copies d n) T) t := by
  induction n generalizing H s with
  | zero => exact ⟨s, le_rfl, h⟩
  | succ n ih =>
    have h' := (score_assoc (rho (d+1)) (copies (d+1) n) T).mp h
    obtain ⟨t, ht, hu⟩ := score_insert hd h'
    obtain ⟨w, hw, hv⟩ := ih ((score_move _ _ _).mp hu)
    exact ⟨w, ht.trans hw, (score_assoc (rho d) (copies d n) T).mpr
      ((score_move _ _ _).mp hv)⟩

/-- Increasing the local dimension by one cannot improve any block rate. -/
theorem block_of_succ (hd : 2 ≤ d) {ε : ℝ} (h : block (d+1) n k ε) :
    block d n k ε := by
  obtain ⟨s, hs, he⟩ := h
  obtain ⟨t, ht, hu⟩ := score_insert_all hd n ((score_unit_right _).mpr hs)
  exact ⟨t, (score_unit_right _).mp hu, he.trans ht⟩

/-- The unscaled distillation rate is nonincreasing in the local dimension. -/
theorem LOCC_antitone : AntitoneOn LOCC (Set.Ici 2) := by
  apply antitoneOn_nat_Ici_of_succ_le
  intro d hd
  rw [LOCC_eq hd, LOCC_eq (by omega : 2 ≤ d+1)]
  apply csSup_le_csSup (rate_bddAbove (block_converse hd)) ⟨0, Set.mem_insert _ _⟩
  rintro x (rfl | hx)
  · exact Set.mem_insert _ _
  apply Set.mem_insert_of_mem
  refine ⟨hx.1, fun ε hε => ?_⟩
  filter_upwards [hx.2 ε hε] with n hn
  obtain ⟨k, hk, h⟩ := hn
  exact ⟨k, hk, block_of_succ hd h⟩

end E17
