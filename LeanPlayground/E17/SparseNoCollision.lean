module

public import LeanPlayground.E17.SparseDesign

/-!
# Conditioning on codes that separate all output rows

At least half the total mass remains if the expected number of missed
differences is at most one half. Keeping the conditional edge laws fixed
preserves their same-row probability bound, while the mixed-row bound
increases by at most a factor of two.
-/

@[expose] public noncomputable section
namespace E17.Design

private theorem restrict_le {I : Type} [Fintype I] (p : I → Prop) [DecidablePred p]
    (f : I → ℝ) (hf : ∀ l, 0 ≤ f l) :
    (∑ l : Subtype p, f l.val) ≤ ∑ l, f l := by
  rw [← Fintype.sum_subtype_add_sum_subtype p f]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => hf _)

private theorem retained_mass {I T : Type} [Fintype I] [Fintype T] (w : I → ℝ)
    (miss : I → T → Bool) {q : ℝ} (hw : ∀ l, 0 ≤ w l) (hm : ∑ l, w l = 1)
    (hp : ∀ t, (∑ l, if miss l t then w l else 0) = q)
    (h : (Fintype.card T:ℝ)*q ≤ 1/2) :
    1/2 ≤ ∑ l : {l // ∀ t, miss l t = false}, w l.val := by
  let good (l : I) := ∀ t, miss l t = false
  let loss (l : I) := ∑ t, if miss l t then w l else 0
  have hl (l : I) : 0 ≤ loss l :=
    Finset.sum_nonneg fun _ _ => ite_nonneg (hw _) le_rfl
  have hb : (∑ l : {l // ¬ good l}, w l.val) ≤ 1/2 := by
    calc
      _ ≤ ∑ l : {l // ¬ good l}, loss l.val := by
        apply Finset.sum_le_sum
        rintro ⟨l,hn⟩ _
        obtain ⟨t,ht⟩ := not_forall.mp hn
        have he : miss l t = true := by simpa using ht
        have hs := Finset.single_le_sum (s := Finset.univ)
          (f := fun t => if miss l t then w l else 0)
          (fun _ _ => ite_nonneg (hw l) le_rfl) (Finset.mem_univ t)
        rw [ite_eq_left he] at hs
        exact hs
      _ ≤ ∑ l, loss l := restrict_le _ loss hl
      _ = (Fintype.card T:ℝ)*q := by
        unfold loss
        rw [Finset.sum_comm]
        simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 1/2 := h
  have he := (Fintype.sum_subtype_add_sum_subtype good w).trans hm
  change 1/2 ≤ ∑ l : Subtype good, w l.val
  linarith only [he,hb]

/-- Draw a separating code from the conditional law, then draw its edge
list as before. All distinct-row diagonal entries now vanish identically. -/
theorem condition {H T : Type} [DecidableEq H] [Fintype T] {k : ℕ}
    {Δ : Out k → Out k → Option T} {R : Bi H} {c r q : ℝ}
    (D : Design k T Δ R c r q) (hΔ : ∀ i j, Δ i j = none ↔ i = j)
    (h : (Fintype.card T:ℝ)*q ≤ 1/2) (hr : 0 ≤ r) :
    ∃ S : Sampler (Out k) R c (2*r), ∀ l i j, i ≠ j →
      R (S.x l i, S.y l j) (S.x l i, S.y l j) = 0 := by
  let good (l : D.I) := ∀ t, D.miss l t = false
  let M := ∑ l : Subtype good, D.w l.val
  have hM : 1/2 ≤ M := retained_mass D.w D.miss D.nonneg D.mass D.prob h
  have hpos : 0 < M := by linarith
  let Ω := Σ l : Subtype good, (D.S l.val).I
  let wt (z : Ω) := M⁻¹ * (D.w z.1.val * (D.S z.1.val).w z.2)
  let X (z : Ω) := (D.S z.1.val).x z.2
  let Y (z : Ω) := (D.S z.1.val).y z.2
  let mass (i j : Out k) (u v : H) (l : D.I) := D.w l * ∑ a : (D.S l).I,
    if (D.S l).x a i = u ∧ (D.S l).y a j = v then (D.S l).w a else 0
  have event (i j : Out k) (u v : H) :
      (∑ z : Ω, if X z i = u ∧ Y z j = v then wt z else 0) =
        M⁻¹ * ∑ l : Subtype good, mass i j u v l.val := by
    rw [Fintype.sum_sigma]
    simp only [X, Y, wt, mass, Finset.mul_sum, mul_ite, mul_zero]
  refine ⟨{
    I := Ω
    w := wt
    x := X
    y := Y
    a := fun z => (D.S z.1.val).a z.2
    nonneg := fun z => mul_nonneg (by positivity)
      (mul_nonneg (D.nonneg _) ((D.S _).nonneg _))
    mass := ?_
    unit := fun z => (D.S z.1.val).unit z.2
    entry := fun z => (D.S z.1.val).entry z.2
    same := ?_
    diff := ?_
  }, ?_⟩
  · rw [Fintype.sum_sigma]
    simp only [wt, ← Finset.mul_sum, Sampler.mass, mul_one]
    exact inv_mul_cancel₀ hpos.ne'
  · intro i u v
    rw [event, inv_mul_le_iff₀ hpos]
    unfold M
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_left ((D.S l.val).same i u v) (D.nonneg l.val)
  · intro i j hij u v
    rw [event, inv_mul_le_iff₀ hpos]
    have hm (l : D.I) : 0 ≤ mass i j u v l := mul_nonneg (D.nonneg l)
      (Finset.sum_nonneg fun a _ => ite_nonneg ((D.S l).nonneg a) le_rfl)
    apply le_trans (restrict_le good _ hm)
    exact (D.diff i j hij u v).trans
      (by linarith only [mul_le_mul_of_nonneg_right hM hr])
  · intro z i j hij
    cases he : Δ i j with
    | none => exact (hij ((hΔ i j).mp he)).elim
    | some t => exact D.zero z.1.val i j t he (z.1.property t) z.2

end E17.Design
