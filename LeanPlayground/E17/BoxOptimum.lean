module

public import LeanPlayground.E17.BoxAdaptive
public import LeanPlayground.E17.BoxConverse

/-!
# Exact finite-block optimum for the restricted first instrument

The score supremum is a binomial average of the unrestricted score
suprema at the lower dimension. No maximising protocol is required.
The lower bound chooses a continuation within the same additive error
for each possible number of retained pairs.
-/

@[expose] public noncomputable section
namespace E17.Box

private theorem average_error {p ε : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {u v : ℕ → ℝ} (h : ∀ j, u j - ε ≤ v j) (n j : ℕ) :
    average p u n j - ε ≤ average p v n j := by
  induction n generalizing j with
  | zero => exact h j
  | succ n ih =>
    rw [average, average]
    linarith only [mul_le_mul_of_nonneg_left (ih (j+1)) hp,
      mul_le_mul_of_nonneg_left (ih j) (sub_nonneg.mpr hp')]

/-- The optimal score equals the expected optimal continuation score
for the binomial number of retained lower-dimensional pairs. -/
theorem optimum_eq {d c n k : ℕ} (hc : 2 ≤ c) (hd : c < d) :
    sSup {s | Front d c n k s} =
      average (((c:ℝ)-1)/(d-1)) (fun j => sSup {t | Score k (copies c j) t}) n 0 := by
  let p := ((c:ℝ)-1)/(d-1)
  let u := fun j => sSup {t | Score k (copies c j) t}
  let S := {s | Front d c n k s}
  have hub (j : ℕ) (t : ℝ) (ht : Score k (copies c j) t) : t ≤ u j := by
    obtain ⟨P, N, hp, hn, he, _⟩ := copies_cost hc j
    exact le_csSup (s := {t | Score k (copies c j) t})
      ⟨_, fun _ h => Score.bound h hp hn he⟩ ht
  have hbound : ∀ s ∈ S, s ≤ average p u n 0 :=
    fun _ h => Front.average_le hc hd.le h hub
  have hne : S.Nonempty :=
    ⟨_, collect_adaptive hc hd (v := fun _ => 0) (fun _ => .giveUp _)⟩
  apply le_antisymm (csSup_le hne hbound)
  by_contra! hlt
  obtain ⟨a, ha, ha'⟩ := exists_between (show sSup S < average p u n 0 from hlt)
  let ε := average p u n 0 - a
  have hε : 0 < ε := sub_pos.mpr ha'
  have hsel (j : ℕ) : ∃ t, Score k (copies c j) t ∧ u j - ε < t :=
    exists_lt_of_lt_csSup (s := {t | Score k (copies c j) t})
      ⟨0, .giveUp _⟩ (sub_lt_self _ hε)
  choose v hv hv' using hsel
  have hc' : (2:ℝ) ≤ c := by exact_mod_cast hc
  have hd' : (c:ℝ) < d := by exact_mod_cast hd
  have hp : 0 ≤ p := div_nonneg (by linarith) (by linarith)
  have hp' : p ≤ 1 := (div_le_one (by linarith : 0 < (d:ℝ)-1)).mpr (by linarith)
  apply ha.not_ge
  calc
    a = average p u n 0 - ε := (sub_sub_cancel _ _).symm
    _ ≤ average p v n 0 := average_error hp hp' (fun j => (hv' j).le) n 0
    _ ≤ sSup S := le_csSup ⟨_, hbound⟩ (collect_adaptive hc hd hv)

end E17.Box
