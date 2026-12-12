module

public import LeanPlayground.E17.BoxSplit
public import LeanPlayground.E17.BoxColumns

/-!
# One coordinate of a restricted first outcome

Pull the continuation score back to an effect before splitting the input.
Thus the later measurements need not respect the coordinate restriction.
A retained coordinate gives another antisymmetric input of dimension c.
Each dropped coordinate fixes both local symbols.
-/
@[expose] public noncomputable section
namespace E17.Box
open Matrix

private theorem sum_components {L J X Y : Type} [Fintype L] [Fintype J] [Fintype X]
    (S : Finset Y) (E U : L → Bi J) (V : L → X → Y → Bi J) (a b t : ℝ) :
    ∑ i, t * (E i * (a • U i + b • ∑ x, ∑ y ∈ S, V i x y)).trace.re =
    a * ∑ i, t * (E i * U i).trace.re +
    b * ∑ x, ∑ y ∈ S, ∑ i, t * (E i * V i x y).trace.re := by
  simp only [Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_sum, Matrix.trace_smul, Complex.add_re, Complex.re_sum, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_add,
    Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring

theorem Bound.step {d c k : ℕ} (hc : 2 ≤ c) (hd : c ≤ d)
    {H : Type} [Fintype H] [DecidableEq H] {R : Bi H} {T : H → Prop} {a b : ℝ}
    (f : Fin c ↪ Fin d)
    (yes : Bound k (par (rho c) R) (fun x => T x.2) a)
    (no : Bound k R T b) :
    Bound k (par (rho d) R) (fun x => x.1 ∈ Set.range f ∧ T x.2)
      ((((c:ℝ)-1)/(d-1))*a + (1-((c:ℝ)-1)/(d-1))*b) := by
  intro J L _ _ _ A B ha hb s hs
  have ha' : ∀ i x y, x ∉ Set.range f → A i (x,y) = 0 :=
    fun i x y hx => ha i (x,y) fun h => hx h.1
  choose E _ _ he hr using fun l => Merge.effect (hs l)
  let U l := act (keep f A) (keep f (B l)) (par (rho c) R)
  let V l (x : Fin c) (y : Fin d) := act (slice (f x) A) (slice y (B l)) R
  have h₁ := yes (keep f A) _ (fun i x hx => ha i (f x.1,x.2) fun h => hx h.2)
    (keep_complete f hb) _ (fun l => hr l (U l))
  rw [keep_hs2 f A ha', Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h₁
  have h₂ (x : Fin c) (y : Fin d) := no (slice (f x) A) _
    (fun i z hz => ha i (f x,z) fun h => hz h.2)
    (slice_complete y hb) _ (fun l => hr l (V l x y))
  have h₃ := Finset.sum_le_sum (s := Finset.univ) fun x _ =>
    Finset.sum_le_sum (s := outside f) fun y _ => h₂ x y
  simp only [Finset.sum_const, nsmul_eq_mul, outside_card, Nat.cast_sub hd] at h₃
  conv_rhs at h₃ => simp only [div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul,
    slice_hs2 f A ha']
  have hc' : 2 ≤ (c:ℝ) := by exact_mod_cast hc
  have hd' : (c:ℝ) ≤ d := by exact_mod_cast hd
  have hcp : 0 < (c:ℝ) := by linarith
  have hdp : 0 < (d:ℝ) := by linarith
  have hda : 0 < (d:ℝ)-1 := by linarith
  have hca : 0 < (c:ℝ)-1 := by linarith
  have hsum := sum_components (outside f) E U V (((c:ℝ)*(c-1))/((d:ℝ)*(d-1)))
    (((d:ℝ)*(d-1))⁻¹) ((2:ℝ)^k)
  simp only [he, split hc hd f A _ ha' R, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [hsum]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₃ (by positivity))) ?_
  apply le_of_eq
  by_cases h : (Fintype.card H : ℝ) = 0
  · simp [h]
  field_simp
  ring

end E17.Box
