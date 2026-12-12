module

public import LeanPlayground.E17.DoubleConverse
public import LeanPlayground.E17.SingleCopy
public import LeanPlayground.E17.SepNegativity

/-!
# Uniform separation and a complete list of short exact SEP transformations

For zero, one or two inputs the only nontrivial exact conversions are
discarding extra input singlets and converting two qutrit pairs into a
singlet. A common positive error floor applies to every other triple,
independently of the dimension and number of requested Bell pairs.
-/

@[expose] public noncomputable section
namespace E17

variable {d n k : ℕ}

def shortTarget (d n k : ℕ) : Prop :=
  k = 0 ∨ (d = 2 ∧ k ≤ n) ∨ (d = 3 ∧ n = 2 ∧ k = 1)

private theorem short_attain (hd : 2 ≤ d) (h : shortTarget d n k) :
    ∃ (I : Type) (_ : Fintype I) (A B : I → Matrix (Out k) (word d n) ℂ),
      ProductTP A B ∧ (∑ i, act (A i) (B i) (copies d n)) = bellProj (Out k) := by
  rcases h with rfl|⟨rfl,hk⟩|⟨rfl,rfl,rfl⟩
  · have hpos : 1 < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
    obtain ⟨I,_,A,B,ht,_,_,he⟩ := sparse_exact_output (n := n) (k := 0) hd
      (by
        rw [pow_zero, sub_self, mul_zero]
        exact pow_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr hpos.le)) _)
    exact ⟨I,inferInstance,A,B,ht,he⟩
  · have h : prepares 2 n k 0 := binary_prepares.mpr (by
      rw [min_eq_right hk, div_self (by positivity), sub_self])
    obtain ⟨S,hr,he⟩ := h
    obtain ⟨I,_,A,B,ht,hs⟩ := hr.productTP
    have hc := copies_state hd n
    exact ⟨I,inferInstance,A,B,ht,hs.symm.trans (he.eq_bell (hr.psd hc.1)
      (hr.trace_eq.trans hc.2))⟩
  · exact (two_copy_sep_iff hd).mpr le_rfl

/-- Except at (4,2,1) negativity gives at least a 1/50 error floor. -/
private theorem short_bound (hd : 2 ≤ d) (hn : n ≤ 2) (ht : ¬shortTarget d n k)
    (he : ¬(d = 4 ∧ n = 2 ∧ k = 1)) :
    (1 + 2/(d:ℝ))^n ≤ (2:ℝ)^k * (1 - 1/50) := by
  unfold shortTarget at ht
  have hk : 1 ≤ k := by omega
  have h₂ (l : ℕ) (h : l ≤ k) : (2:ℝ)^l ≤ (2:ℝ)^k :=
    pow_le_pow_right₀ (by norm_num) h
  by_cases hd₂ : d = 2
  · subst d
    have h := h₂ (n+1) (by omega)
    rw [pow_succ] at h
    norm_num
    linarith [show 0 < (2:ℝ)^n by positivity]
  have hdiv (m : ℕ) (hm : 0 < m) (hm' : m ≤ d) : 1 + 2/(d:ℝ) ≤ 1 + 2/(m:ℝ) :=
    add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by exact_mod_cast hm')) _
  by_cases hn' : n ≤ 1
  · have h := (pow_le_pow_right₀ (show 1 ≤ 1 + 2/(d:ℝ) by
      exact le_add_of_nonneg_right (by positivity)) hn')
    rw [pow_one] at h
    have ha := h.trans (hdiv 3 (by decide) (by omega))
    norm_num at ha
    linarith [h₂ 1 hk]
  have h : n = 2 := by omega
  subst n
  by_cases hk' : k = 1
  · subst k
    have ha := pow_le_pow_left₀ (by positivity) (hdiv 5 (by decide) (by omega)) 2
    norm_num at ha ⊢
    linarith
  have ha := pow_le_pow_left₀ (by positivity) (hdiv 3 (by decide) (by omega)) 2
  norm_num at ha
  linarith [h₂ 2 (by omega)]

theorem short_error :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d n k : ℕ, 2 ≤ d → n ≤ 2 → ¬shortTarget d n k →
      ∀ {I : Type} [Fintype I] (A B : I → Matrix (Out k) (word d n) ℂ), ProductTP A B →
      ∀ δ : ℝ, testClose (∑ i, act (A i) (B i) (copies d n)) (bellProj (Out k)) δ →
        ε ≤ δ := by
  obtain ⟨ε,hε,h⟩ := two_copy_error (show 4 ≤ 4 by decide)
  refine ⟨min ε (1/50), lt_min hε (by norm_num), ?_⟩
  intro d n k hd hn ht I _ A B hp δ he
  by_cases hx : d = 4 ∧ n = 2 ∧ k = 1
  · obtain ⟨rfl,rfl,rfl⟩ := hx
    exact (min_le_left _ _).trans (h A B hp δ he)
  have hu := ((SepScoreAt.of_product hp (Fintype.card_fin (2^k))).negativity hd).trans
    (short_bound hd hn ht hx)
  have hl := he.bell_error
  simp only [Out, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at hl
  apply le_trans (min_le_right _ _)
  rw [sub_le_comm, le_div_iff₀ (by positivity), mul_comm] at hl
  have hδ := le_of_mul_le_mul_left (hl.trans hu) (by positivity)
  linarith only [hδ]

theorem short_sep_iff (hd : 2 ≤ d) (hn : n ≤ 2) :
    (∃ (I : Type) (_ : Fintype I) (A B : I → Matrix (Out k) (word d n) ℂ),
      ProductTP A B ∧ (∑ i, act (A i) (B i) (copies d n)) = bellProj (Out k)) ↔
      shortTarget d n k := by
  refine ⟨?_,short_attain hd⟩
  rintro ⟨I,_,A,B,ht,he⟩
  by_contra hh
  obtain ⟨_,hε,h⟩ := short_error
  exact hε.not_ge (h d n k hd hn hh A B ht 0 (by rw [he]; intro M _ _; simp))

theorem short_closure :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d n k : ℕ, 2 ≤ d → n ≤ 2 → ¬shortTarget d n k →
      ∀ δ : ℝ, preparesClosure d n k δ → ε ≤ δ := by
  obtain ⟨ε,hε,h⟩ := short_error
  refine ⟨ε,hε,fun d n k hd hn ht δ hh => le_of_forall_pos_le_add fun η hη => ?_⟩
  obtain ⟨T,hr,he⟩ := hh.approx hη
  obtain ⟨I,_,A,B,htp,rfl⟩ := hr.productTP
  exact h d n k hd hn ht A B htp _ he

end E17
