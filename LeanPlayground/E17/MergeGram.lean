module

public import LeanPlayground.E17.MergeBasic

/-!
# Coherent encoding for a family with a common Gram matrix

For a fixed side-information symbol the possible inputs have a Gram matrix
with two eigenspaces, constants and their orthogonal complement. We lift
these projections to the auxiliary space and transfer the input columns
to an arbitrary family of output columns with the same Gram matrix.
-/

@[expose] public noncomputable section
namespace E17.Merge
open Matrix

private theorem split_gram {I H L : Type} [Fintype I] [DecidableEq I] [Fintype H]
    [Fintype L] {m r : ℝ} (hm : 1 < m) (hm' : (Fintype.card I : ℝ) = m)
    (hr : 0 < r) (hr' : r < 1) (X : Matrix H I ℝ) (Y : Matrix L I ℝ)
    (hx : ∀ i j, (Xᵀ * X) i j = if i = j then 1 else 1 - m*r/(m-1))
    (hy : Xᵀ * X = Yᵀ * Y) :
    ∃ (P : Bool → Matrix H H ℝ) (W : Matrix L H ℝ),
      (∀ b, (P b)ᵀ = P b) ∧
      (∀ b c, P b * P c = if b = c then P b else 0) ∧
      (∀ b, trace (P b) = if b then m-1 else 1) ∧
      (∀ i b, (Xᵀ * (P b * X)) i i = if b then r else 1-r) ∧
      Wᵀ * W = P false + P true ∧ W * X = Y := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m - 1 := by linarith
  let C : Matrix I I ℝ := Matrix.of fun _ _ => m⁻¹
  have hc : C * C = C := by
    ext i j
    simp only [Matrix.mul_apply, C, Matrix.of_apply, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hm']
    field_simp
  have ht : trace C = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, C, Matrix.of_apply, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, hm']
    field_simp
  let T : Bool → Matrix I I ℝ := fun b => if b then 1 - C else C
  have ts : ∀ b, (T b)ᵀ = T b := by
    have hcs : Cᵀ = C := rfl
    intro b
    cases b <;> simp [T, Matrix.transpose_sub, hcs]
  have tt : ∀ b c, T b * T c = if b = c then T b else 0 := by
    intro b c
    cases b <;> cases c <;>
      simp [T, Matrix.mul_sub, Matrix.sub_mul, hc]
  have t1 : T false + T true = 1 := by simp [T]
  let a : Bool → ℝ := fun b => if b then m*r/(m-1) else m*(1-r)
  have ha : ∀ b, a b ≠ 0 := by
    have h : 0 < 1 - r := by linarith
    intro b
    cases b <;> simp only [a, ↓reduceIte, Bool.false_eq_true] <;> positivity
  let G := Xᵀ * X
  have hg : G = a false • T false + a true • T true := by
    ext i j
    simp only [G, hx, a, T, C, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply, Bool.false_eq_true, ↓reduceIte]
    split <;> field_simp <;> ring
  have tg : ∀ b, T b * G = a b • T b := by
    intro b
    rw [hg, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, tt, tt]
    cases b <;> simp
  have gt : ∀ b, G * T b = a b • T b := by
    intro b
    rw [hg, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, tt, tt]
    cases b <;> simp
  let R := fun b => (a b)⁻¹ • T b
  have rs : ∀ b, (R b)ᵀ = R b := by
    intro b
    simp only [R, Matrix.transpose_smul, ts]
  have rg : ∀ b, R b * G = T b := by
    intro b
    rw [show R b = (a b)⁻¹ • T b from rfl, Matrix.smul_mul, tg, smul_smul,
      inv_mul_cancel₀ (ha b), one_smul]
  let D := R false + R true
  have ds : Dᵀ = D := by simp only [D, Matrix.transpose_add, rs]
  have dg : D * G = 1 := by rw [show D = R false + R true from rfl, Matrix.add_mul, rg, rg, t1]
  let P := fun b => X * R b * Xᵀ
  let W := Y * D * Xᵀ
  have px : ∀ b, P b * X = X * T b := by
    intro b
    change X * R b * Xᵀ * X = _
    rw [Matrix.mul_assoc, Matrix.mul_assoc, rg]
  refine ⟨P, W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    simp only [P, Matrix.transpose_mul, Matrix.transpose_transpose, rs, Matrix.mul_assoc]
  · intro b c
    change P b * (X * R c * Xᵀ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, px, Matrix.mul_assoc X (T b) (R c)]
    have tr : T b * R c = if b = c then R b else 0 := by
      rw [show R c = (a c)⁻¹ • T c from rfl, Matrix.mul_smul, tt]
      split
      · subst c
        rfl
      · rw [smul_zero]
    rw [tr]
    split <;> simp [P]
  · intro b
    change trace (X * R b * Xᵀ) = _
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, rg]
    cases b <;> simp [T, Matrix.trace_sub, ht, hm']
  · intro i b
    rw [px, ← Matrix.mul_assoc, gt]
    cases b <;> simp only [T, a, C, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.of_apply, Bool.false_eq_true, ↓reduceIte] <;>
      field_simp
  · have wy : Wᵀ * Y = X := by
      change (Y * D * Xᵀ)ᵀ * Y = _
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        ds, Matrix.mul_assoc, Matrix.mul_assoc, ← hy, dg, Matrix.mul_one]
    change Wᵀ * (Y * D * Xᵀ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, wy]
    simp only [D, Matrix.mul_add, Matrix.add_mul, P]
  · change Y * D * Xᵀ * X = _
    rw [Matrix.mul_assoc, Matrix.mul_assoc, dg, Matrix.mul_one]

/-- A common input alphabet, the two spectral projections for each side
symbol, and a controlled partial isometry to any matching output alphabet. -/
theorem gram_code {d : ℕ} (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r)
    (hr' : r < ((d : ℝ) - 2) / (d - 1)) {L : Type} [Fintype L]
    (Y : Fin d → Fin d → L → ℝ)
    (hg : ∀ x y z, x ≠ y → z ≠ y →
      Y x y ⬝ᵥ Y z y = if x = z then 1 else 1 - ((d : ℝ)-1)*r/(d-2)) :
    ∃ (φ : Fin d → Option (Fin d) → ℝ)
      (P : Fin d → Bool → Matrix (Option (Fin d)) (Option (Fin d)) ℝ)
      (W : Fin d → Matrix L (Option (Fin d)) ℝ),
      (∀ x, energy (φ x) = 1) ∧ (∀ y b, (P y b)ᵀ = P y b) ∧
      (∀ y b c, P y b * P y c = if b = c then P y b else 0) ∧
      (∀ y b, trace (P y b) = if b then (d : ℝ)-2 else 1) ∧
      (∀ x y, x ≠ y → ∀ b, φ x ⬝ᵥ (P y b *ᵥ φ x) = if b then r else 1-r) ∧
      (∀ y, (W y)ᵀ * W y = P y false + P y true) ∧
      (∀ x y, x ≠ y → W y *ᵥ φ x = Y x y) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : 0 < (d : ℝ) - 1 := by linarith
  have hd2 : 0 < (d : ℝ) - 2 := by linarith
  have hr1 := (lt_div_iff₀ hd1).mp hr'
  have hr2 : r < 1 := lt_trans hr' ((div_lt_iff₀ hd1).mpr (by linarith))
  let t := ((d : ℝ)-1)*r/(d-2)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : 0 ≤ 1 - t := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ hd2).mpr (by linarith)
  let φ : Fin d → Option (Fin d) → ℝ := fun x i =>
    match i with
    | none => Real.sqrt (1-t)
    | some j => if j = x then Real.sqrt t else 0
  have hφ : ∀ x z, φ x ⬝ᵥ φ z = if x = z then 1 else 1 - t := by
    intro x z
    rw [dotProduct, Fintype.sum_option]
    simp only [φ, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Real.mul_self_sqrt ht']
    split
    · rw [Real.mul_self_sqrt ht]
      ring
    · simp
  have hnorm : ∀ x, energy (φ x) = 1 := by
    intro x
    simpa only [energy, sq, dotProduct, ↓reduceIte] using hφ x x
  have hsub : (d : ℝ) - 1 - 1 = d - 2 := by ring
  have aux : ∀ y, ∃ (P : Bool → Matrix (Option (Fin d)) (Option (Fin d)) ℝ)
      (W : Matrix L (Option (Fin d)) ℝ),
      (∀ b, (P b)ᵀ = P b) ∧ (∀ b c, P b * P c = if b = c then P b else 0) ∧
      (∀ b, trace (P b) = if b then (d : ℝ)-2 else 1) ∧
      (∀ x, x ≠ y → ∀ b, φ x ⬝ᵥ (P b *ᵥ φ x) = if b then r else 1-r) ∧
      Wᵀ * W = P false + P true ∧ (∀ x, x ≠ y → W *ᵥ φ x = Y x y) := by
    intro y
    let I := {x : Fin d // x ≠ y}
    let X : Matrix (Option (Fin d)) I ℝ := Matrix.of fun i x => φ x.val i
    let Z : Matrix L I ℝ := Matrix.of fun j x => Y x.val y j
    have hi : (Fintype.card I : ℝ) = (d : ℝ) - 1 := by
      change (Fintype.card {x : Fin d // ¬ x = y} : ℝ) = _
      rw [Fintype.card_subtype_compl (fun x => x = y)]
      simp [Nat.cast_sub (show 1 ≤ d by omega)]
    have hx : ∀ i j, (Xᵀ * X) i j =
        if i = j then 1 else 1 - ((d : ℝ)-1)*r/(d-1-1) := by
      intro i j
      change φ i.val ⬝ᵥ φ j.val = _
      rw [hφ, hsub]
      simp only [Subtype.val_inj, t]
    have hz : Xᵀ * X = Zᵀ * Z := by
      ext i j
      change φ i.val ⬝ᵥ φ j.val = Y i.val y ⬝ᵥ Y j.val y
      rw [hφ, hg i.val y j.val i.property j.property]
    obtain ⟨P, W, hs, hp, htr, he, hw, hwx⟩ := split_gram (by linarith) hi hr hr2 X Z hx hz
    refine ⟨P, W, hs, hp, ?_, ?_, hw, ?_⟩
    · simpa only [hsub] using htr
    · intro x h b
      exact he ⟨x, h⟩ b
    · intro x h
      funext j
      exact congrArg (fun A : Matrix L I ℝ => A j ⟨x,h⟩) hwx
  choose P W h using aux
  refine ⟨φ, P, W, hnorm, fun y => (h y).1, fun y => (h y).2.1, fun y => (h y).2.2.1,
    fun x y => (h y).2.2.2.1 x, fun y => (h y).2.2.2.2.1, fun x y => (h y).2.2.2.2.2 x⟩

end E17.Merge
