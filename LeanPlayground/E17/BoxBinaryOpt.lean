module

public import LeanPlayground.E17.BoxOptimum
public import LeanPlayground.E17.BoxBinary
public import LeanPlayground.E17.BoxRun

/-! # Exact, attained Bell score with a binary restriction at every site -/

@[expose] public noncomputable section
namespace E17.Box

/-- Unnormalised optimal Bell overlap. Divide by `2^k` for the pass probability. -/
def binaryValue (d n k : ℕ) : ℝ :=
  average (1/((d:ℝ)-1)) (fun j => (2:ℝ)^(min j k)) n 0

variable {d n k : ℕ} {δ : ℝ}

theorem binary_greatest (hd : 2 < d) :
    IsGreatest {s | Front d 2 n k s} (binaryValue d n k) := by
  have he : ((((2:ℕ):ℝ)-1)/(d-1)) = 1/((d:ℝ)-1) := by norm_num
  unfold binaryValue
  rw [← he]
  exact ⟨collect_adaptive le_rfl hd (fun j => binary_score j k),
    fun _ h => Front.average_le le_rfl hd.le h (fun j _ => binary_upper j k)⟩

theorem binary_output (hd : 2 < d) :
    IsGreatest {s | ∃ S, FrontRun d 2 n k S ∧ overlap S = s} (binaryValue d n k) := by
  obtain ⟨h₁,h₂⟩ := binary_greatest (n := n) (k := k) hd
  obtain ⟨S,hS,hs⟩ := Front.run h₁ hd.le
  refine ⟨⟨S,hS,le_antisymm (h₂ hS.score) hs⟩, ?_⟩
  rintro _ ⟨T,hT,rfl⟩
  exact h₂ hT.score

theorem binary_iff (hd : 2 < d) :
    frontBlock d 2 n k δ ↔ (2:ℝ)^k * (1-δ) ≤ binaryValue d n k := by
  obtain ⟨h₁,h₂⟩ := binary_greatest (n := n) (k := k) hd
  exact ⟨fun ⟨_,h,h'⟩ => h'.trans (h₂ h), fun h => ⟨_,h₁,h⟩⟩

theorem binary_one (hd : 2 ≤ d) (hk : 1 ≤ k) :
    binaryValue d 1 k = (d:ℝ)/(d-1) := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have h : (d:ℝ) - 1 ≠ 0 := by linarith
  simp only [binaryValue, average, zero_add, min_eq_left hk, zero_min, pow_one, pow_zero]
  field_simp
  ring

/-- At and above one requested pair per input the truncation disappears. -/
theorem binary_large (hd : 2 ≤ d) (hk : n ≤ k) :
    binaryValue d n k = ((d:ℝ)/(d-1))^n := by
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have h : (d:ℝ) - 1 ≠ 0 := by linarith
  suffices hh : ∀ m j : ℕ, m+j ≤ k →
      average (1/((d:ℝ)-1)) (fun i => (2:ℝ)^(min i k)) m j =
        2^j * ((d:ℝ)/(d-1))^m by
    simpa only [binaryValue, pow_zero, one_mul] using hh n 0 hk
  intro m
  induction m with
  | zero =>
    intro j hj
    rw [average, min_eq_left (by omega : j ≤ k), pow_zero, mul_one]
  | succ m ih =>
    intro j hj
    rw [average, ih (j+1) (by omega), ih j (by omega), pow_succ, pow_succ]
    field_simp
    ring

end E17.Box
