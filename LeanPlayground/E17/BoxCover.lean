module

public import LeanPlayground.E17.BoxConverse
public import LeanPlayground.E17.BoxBinaryOpt
public import LeanPlayground.E17.BoxCauchy
public import LeanPlayground.E17.BoxPartition

/-!
# Coherent unions of coordinate boxes

The first measurement does not have to reveal which box contains the
input word. Split the entries of one filter disjointly across a cover.
Pull the fixed continuation back to a positive effect and apply Cauchy's
inequality before summing the branch estimates. The penalty is the size
of the cover, independently of the number of measurement outcomes.
-/
@[expose] public noncomputable section
namespace E17.Box
open Matrix

variable {d n k : ℕ} {M : ℕ → ℕ} {δ : ℝ}

def covered (d : ℕ) (M : ℕ → ℕ) (n k : ℕ) (δ : ℝ) : Prop :=
  ∃ (J I L : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Fintype I) (_ : Fintype L)
    (A : I → Matrix J (word d n) ℂ) (B : I → L → Matrix J (word d n) ℂ)
    (S : I → L → Bi (Out k)),
    Complete A ∧ (∀ i, Complete (B i)) ∧
    (∀ i, ∃ f : Fin (M n) → BoxLabels d 2 n,
      ∀ a x, A i a x ≠ 0 → ∃ t, inside n (f t) x) ∧
    (∀ i l, Run (Out k) (act (A i) (B i l) (copies d n)) (S i l)) ∧
    testClose (∑ i, ∑ l, S i l) (bellProj (Out k)) δ

theorem frontPrepares.covered (h : frontPrepares d 2 n k δ) (hm : 1 ≤ M n) :
    covered d M n k δ := by
  obtain ⟨T,⟨J,I,L,_,_,_,_,A,B,S,ha,hb,hf,ht,rfl⟩,h⟩ := h
  refine ⟨J,I,L,_,_,_,_,A,B,S,ha,hb,?_,ht,h⟩
  intro i
  obtain ⟨f,hi⟩ := hf i
  exact ⟨fun _ => f,fun a x hax => ⟨⟨0,hm⟩,by_contra fun hn => hax (hi a x hn)⟩⟩

private theorem binary_filter (hd : 2 ≤ d) (f : BoxLabels d 2 n) :
    Bound k (copies d n) (inside n f) (binaryValue d n k) := by
  have he : ((((2:ℕ):ℝ)-1)/(d-1)) = 1/((d:ℝ)-1) := by norm_num
  unfold binaryValue
  rw [← he]
  refine fun {_ _} [_] [_] [_] => filter_average le_rfl hd ?_ f
  intro j J L _ _ _ A B _ hb s hs
  rw [word_card, Nat.cast_pow]
  exact filter_bound le_rfl (fun _ => binary_upper j k) A B hb s hs

theorem filter_cover (hd : 2 ≤ d) {m : ℕ} (f : Fin m → BoxLabels d 2 n) :
    Bound k (copies d n) (fun x => ∃ i, inside n (f i) x) (m * binaryValue d n k) := by
  intro J L _ _ _ A B ha hb s hs
  obtain ⟨C,hC,hA,hc⟩ := partition A f (fun a x hx => by_contra fun he => hx (ha a x he))
  choose E hp _ he ht using fun l => Merge.effect (hs l)
  let t i l := (2:ℝ)^k * (E l * act (C i) (B l) (copies d n)).trace.re
  have h₁ (i : Fin m) := binary_filter (k := k) hd (f i) (C i) B (hC i) hb (t i)
    (fun l => ht l _)
  have h₂ (l : L) : s l ≤ (m:ℝ) * ∑ i, t i l := by
    have h := score_sum (copies_state hd n).1 (hp l) C (B l)
    rw [hA, Fintype.card_fin] at h
    rw [he]
    simp only [t, ← Finset.mul_sum]
    rw [mul_left_comm (m:ℝ)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  apply le_trans (Finset.sum_le_sum fun l _ => h₂ l)
  rw [← Finset.mul_sum, Finset.sum_comm]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h₁ i)
    (Nat.cast_nonneg m : (0:ℝ) ≤ m))
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, hc, mul_assoc]
  exact le_rfl

theorem covered.bound (hd : 2 ≤ d) (h : covered d M n k δ) :
    (2:ℝ)^k * (1-δ) ≤ M n * binaryValue d n k := by
  obtain ⟨J,I,L,_,_,_,_,A,B,S,ha,hb,hf,ht,h⟩ := h
  have hx (i : I) : ∑ l, overlap (S i l) ≤
      (M n * binaryValue d n k) * hs2 (A i) / (Fintype.card (word d n) : ℝ) := by
    obtain ⟨f,hf⟩ := hf i
    exact filter_cover hd f (A i) (B i) (fun a x hx => by_contra fun he => hx (hf a x he))
      (hb i) _ (fun l => (ht i l).score (Fintype.card_fin _))
  have he := h.bell_error
  have sum_overlap {K : Type} [Fintype K] (T : K → Bi (Out k)) :
      overlap (∑ i, T i) = ∑ i, overlap (T i) := by
    unfold overlap
    simp only [Matrix.sum_apply, ← Complex.re_sum]
    congr 1
    exact Finset.sum_comm_cycle
  simp only [Out, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, sum_overlap] at he
  rw [mul_comm]
  apply le_trans ((le_div_iff₀ (by positivity)).mp (sub_le_comm.mp he))
  apply le_trans (Finset.sum_le_sum fun i _ => hx i)
  have hp : 0 < d := by omega
  have hn : (Fintype.card (word d n) : ℝ) ≠ 0 := by rw [word_card]; positivity
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, total_hs2 ha,
    mul_assoc, mul_inv_cancel₀ hn, mul_one]
  exact le_rfl

end E17.Box
