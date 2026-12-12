module

public import LeanPlayground.E17.BoxBasic
public import LeanPlayground.E17.Operational

/-!
# Outputs of protocols with coordinate restrictions on Alice's first filters

Each continuation returns an unnormalised matrix on the same output register.
Both translations preserve the first instrument and Bob's response.
-/

@[expose] public noncomputable section
namespace E17.Box
open Matrix
open scoped ComplexOrder

/-- A complete protocol retaining the first-round support condition. -/
def FrontRun (d c n k : ℕ) (T : Bi (Out k)) : Prop :=
  ∃ (J I L : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Fintype I) (_ : Fintype L)
    (A : I → Matrix J (word d n) ℂ) (B : I → L → Matrix J (word d n) ℂ)
    (S : I → L → Bi (Out k)),
    Complete A ∧ (∀ i, Complete (B i)) ∧
    (∀ i, ∃ f : BoxLabels d c n, ∀ a x, ¬ inside n f x → A i a x = 0) ∧
    (∀ i l, Run (Out k) (act (A i) (B i l) (copies d n)) (S i l)) ∧
    T = ∑ i, ∑ l, S i l

def frontPrepares (d c n k : ℕ) (δ : ℝ) : Prop :=
  ∃ T, FrontRun d c n k T ∧ testClose T (bellProj (Out k)) δ

variable {d c n k : ℕ} {s δ : ℝ} {T : Bi (Out k)}

private theorem overlap_sum {I : Type} [Fintype I] (X : I → Bi (Out k)) :
    overlap (∑ i, X i) = ∑ i, overlap (X i) := by
  unfold overlap
  simp only [Matrix.sum_apply, ← Complex.re_sum]
  congr 1
  exact Finset.sum_comm_cycle

theorem FrontRun.run (h : FrontRun d c n k T) : Run (Out k) (copies d n) T := by
  obtain ⟨J,I,L,_,_,_,_,A,B,S,ha,hb,_,hs,rfl⟩ := h
  exact Run.round ha hb hs

theorem FrontRun.score (h : FrontRun d c n k T) : Front d c n k (overlap T) := by
  obtain ⟨J,I,L,_,_,_,_,A,B,S,ha,hb,hf,hs,rfl⟩ := h
  refine ⟨J,I,L,_,_,_,_,A,B,fun i l => overlap (S i l),ha,hb,hf,
    fun i l => (hs i l).score (Fintype.card_fin _), ?_⟩
  simp only [overlap_sum]

theorem Front.run (h : Front d c n k s) (hd : 2 ≤ d) :
    ∃ T, FrontRun d c n k T ∧ s ≤ overlap T := by
  obtain ⟨J,I,L,_,_,_,_,A,B,t,ha,hb,hf,ht,rfl⟩ := h
  have hsub := fun i l => (ht i l).run (Out k) (Fintype.card_fin _)
    ((copies_state hd n).1.mul_mul_conjTranspose_same (Matrix.kronecker (A i) (B i l)))
  choose S hr hle using hsub
  refine ⟨_, ⟨J,I,L,_,_,_,_,A,B,S,ha,hb,hf,hr,rfl⟩, ?_⟩
  simp only [overlap_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => hle i l

theorem frontPrepares.to_block (h : frontPrepares d c n k δ) : frontBlock d c n k δ := by
  obtain ⟨S, hr, h⟩ := h
  refine ⟨overlap S, hr.score, ?_⟩
  have h' := h.bell_error
  simp only [Out, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h'
  rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < (2:ℝ)^k)]
  linarith only [h']

theorem frontBlock.to_prepares (hd : 2 ≤ d) (h : frontBlock d c n k δ) :
    frontPrepares d c n k (2 * Real.sqrt δ) := by
  obtain ⟨s, hs, hle⟩ := h
  obtain ⟨hp, ht⟩ := copies_state hd n
  obtain ⟨S, hr, hS⟩ := hs.run hd
  refine ⟨S, hr, fun M hm hm' => ?_⟩
  apply (testClose_bell (hr.run.psd hp) (hr.run.trace_eq.trans ht) M hm hm').trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.sqrt_le_sqrt
  simp only [Out, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hh : 1 - δ ≤ overlap S / (2:ℝ)^k := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hle.trans hS
  linarith only [hh]

end E17.Box
