module

public import LeanPlayground.E17.EntropyEstimate
public import LeanPlayground.E17.Strict

/-!
# Numerical consequences of a proposed coherent compression inequality

This file is separate from the unconditional proof in ResultsSummary.
The hypothesis Transition is explicit throughout. The argument for it
is in docs/E17-compression.md and has not been formalized in Lean.
-/

@[expose] public noncomputable section
namespace E17.Estimate

def keepProb (d k : ℕ) (r : ℝ) : ℝ :=
  let p := ((k:ℝ)-1) / ((d:ℝ)-1)
  (Real.sqrt (p*(1-r)) + Real.sqrt ((1-p)*r))^2

/-- The unformalized step is the operational rate comparison. -/
def Transition : Prop :=
  ∀ d k : ℕ, 2 ≤ k → k < d → ∀ r : ℝ, 0 < r → r < ((d:ℝ)-2)/((d:ℝ)-1) →
    keepProb d k r * D k - mergeCost d r ≤ D d

private theorem step (h : Transition) {d k : ℕ} {u v : ℝ}
    (w : ℕ) (r a b z : ℝ) (hu : u ≤ D k)
    (hk : 2 ≤ k) (hd : k < d) (hr : 0 < r) (hr1 : r < 1)
    (hr2 : r < ((d:ℝ)-2)/((d:ℝ)-1)) (hw : (d:ℝ)-2 = 2^w*r)
    (hz : 1 ≤ z) (hz' : 1 ≤ z^8*(1-r))
    (ha : a^2 ≤ (((k:ℝ)-1)/((d:ℝ)-1))*(1-r))
    (hb : b^2 ≤ (1-((k:ℝ)-1)/((d:ℝ)-1))*r)
    (hp : 0 ≤ a+b) (hu' : 0 ≤ u)
    (hv : v ≤ (a+b)^2*u - (r*w + (1-r)*8*(z-1)/(69314718/100000000))) :
    v ≤ D d := by
  have he := entropy_upper hr hr1 hw hz hz'
  have hs : (a+b)^2 ≤ keepProb d k r := by
    apply pow_le_pow_left₀ hp _ 2
    exact add_le_add (Real.le_sqrt_of_sq_le ha) (Real.le_sqrt_of_sq_le hb)
  exact hv.trans ((sub_le_sub (mul_le_mul hs hu hu' ((sq_nonneg _).trans hs)) he).trans
    (h d k hk hd r hr hr2))

private theorem level3 (h : Transition) : 0.52550192790246 ≤ D 3 := by
  apply step h 8 (1/2^8) 0.70572436191476 0.04419417382415 1.00048935711129 distill_two.ge <;> norm_num

private theorem level5 (h : Transition) : 0.26751647466559 ≤ D 5 := by
  apply step h 13 (3/2^13) 0.70697729421194 0.01353164693413 1.00004578579928 (level3 h) <;> norm_num

private theorem level9 (h : Transition) : 0.13472823097328 ≤ D 9 := by
  apply step h 17 (7/2^17) 0.7070878991463 0.00516748302942 1.00000667592077 (level5 h) <;> norm_num

private theorem level18 (h : Transition) : 0.06360184865111 ≤ D 18 := by
  apply step h 21 (16/2^21) 0.6859917237043 0.00200974904463 1.00000095367841 (level9 h) <;> norm_num

private theorem level37 (h : Transition) : 0.03007285778789 ≤ D 37 := by
  apply step h 24 (35/2^24) 0.68718355414685 0.00104929988266 1.00000026077063 (level18 h) <;> norm_num

private theorem level77 (h : Transition) : 0.01425268602367 ≤ D 77 := by
  apply step h 28 (75/2^28) 0.68824710546465 0.00038347220607 1.00000003492461 (level37 h) <;> norm_num

private theorem level169 (h : Transition) : 0.00644914105698 ≤ D 169 := by
  apply step h 32 (167/2^32) 0.67259269605843 0.00014592092626 1.00000000486034 (level77 h) <;> norm_num

private theorem level371 (h : Transition) : 0.00292853277988 ≤ D 371 := by
  apply step h 35 (369/2^35) 0.67383532793838 0.00007657078185 1.00000000134242 (level169 h) <;> norm_num

private theorem level829 (h : Transition) : 0.00130869597828 ≤ D 829 := by
  apply step h 39 (827/2^39) 0.66847580562757 0.00002884598743 1.00000000018804 (level371 h) <;> norm_num

theorem of_transition (h : Transition) :
    (5255:ℝ)/10000 < LOCC 3 ∧ (10836:ℝ)/10000 < L := by
  constructor
  · rw [LOCC_eq (by decide : 2 ≤ 3)]
    exact lt_of_lt_of_le (by norm_num) (level3 h)
  · have he := scaled_le_limit (by decide : 2 ≤ 829)
    norm_num at he
    linarith only [he, level829 h]

end E17.Estimate
