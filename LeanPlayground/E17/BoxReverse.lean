module

public import LeanPlayground.E17.BoxCap
public import LeanPlayground.E17.BoxConverse
public import LeanPlayground.E17.BoxTransfer

/-!
# Finite converse for a coordinate-restricted first message

With n restricted sites and j already retained pairs, at most m pairs
survive exactly when at least n+j-m sites are dropped. This formulation
also works when j > m or when n+j ≤ m. The Bernoulli recurrence here
is a bound on a score, without any assumption that an arbitrary protocol
literally measures a success mask.
-/
@[expose] public noncomputable section
namespace E17.Box

private def budget (p ε : ℝ) (k n j m : ℕ) : ℝ :=
  (2:ℝ)^k * (1 - ε * win (1-p) n (n+j-m))

private theorem budget_zero (p ε : ℝ) (k j m : ℕ) :
    budget p ε k 0 j m = (2:ℝ)^k * (1 - ε * (if j ≤ m then 1 else 0)) := by
  unfold budget
  by_cases h : j ≤ m
  · simp [h,Nat.sub_eq_zero_of_le h]
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero
    (show j-m ≠ 0 by omega)
  simp [h, hi]

private theorem budget_succ (p ε : ℝ) (k n j m : ℕ) :
    budget p ε k (n+1) j m =
      p * budget p ε k n (j+1) m + (1-p) * budget p ε k n j m := by
  unfold budget
  rcases le_or_gt m (n+j) with h|h
  · rw [show n+1+j-m = n+j-m+1 by omega, show n+(j+1)-m = n+j-m+1 by omega, win_succ_succ]
    ring
  · rw [show n+1+j-m = 0 by omega, show n+(j+1)-m = 0 by omega, show n+j-m = 0 by omega]
    simp only [win_zero]
    ring

private theorem average_budget (p ε : ℝ) (k m n j : ℕ) :
    average p (fun i => budget p ε k 0 i m) n j = budget p ε k n j m := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih => rw [average, budget_succ p ε k n, ih, ih]

/-- Failure to distill at dimension c limits even protocols using a joint
first filter across all sites of dimension d. -/
theorem Front.converse {d c n k m : ℕ} (hc : 2 ≤ c) (hd : c ≤ d) {ε s : ℝ}
    (h : Front d c n k s) (hh : ¬block c m k ε) :
    s ≤ (2:ℝ)^k * (1 - ε * win (1-(((c:ℝ)-1)/(d-1))) n (n-m)) := by
  change s ≤ budget (((c:ℝ)-1)/(d-1)) ε k n 0 m
  rw [← average_budget]
  apply Front.average_bound hc hd h
  intro j
  rw [budget_zero]
  exact cap hc hh

theorem reverse_transfer {c d : ℕ} (hc : 2 ≤ c) (hd : c ≤ d)
    (n m k : ℕ) (ε : ℝ) (he : 0 < ε)
    (hw : 1/2 ≤ win (1-(((c:ℝ)-1)/(d-1))) n (n-m))
    (h : frontBlock d c n k (ε/4)) : block c m k ε := by
  obtain ⟨s, hs, hl⟩ := h
  by_contra hh
  have hu := le_of_mul_le_mul_left (hl.trans (hs.converse hc hd hh))
    (by positivity : 0 < (2:ℝ)^k)
  linarith only [hu, mul_le_mul_of_nonneg_left hw he.le, he]

theorem upper {c d : ℕ} (hc : 2 ≤ c) (hd : c < d) :
    rate (frontBlock d c) ≤ (((c:ℝ)-1)/(d-1)) * D c :=
  transfer_upper hc hd (reverse_transfer hc hd.le)

end E17.Box
