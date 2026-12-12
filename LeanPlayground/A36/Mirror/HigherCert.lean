module

public import LeanPlayground.A36.Mirror.LowerKernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The certificate for prime powers of exponent at least two

The first estimate handles points with at least one unit on each side.
Each remaining side reduces the modulus by the prime, contributing at
most the previous envelope divided by that prime.
-/

@[expose] public noncomputable section

namespace A36.Mirror

open Finset

theorem Envelope.mono {n : ℕ} [NeZero n] {A B : ℝ} (h : Envelope n A)
    (hab : A ≤ B) : Envelope n B := by
  obtain ⟨F,hF,hS⟩ := h
  exact ⟨F,hF,hS.trans (mul_le_mul_of_nonneg_left hab (by positivity))⟩

theorem Envelope.cert {n : ℕ} [NeZero n] {B : ℝ} (h : Envelope n B) : Cert n B := by
  obtain ⟨F,hF,hS⟩ := h
  refine ⟨fun _ _ => 1, fun x _ z => ∑ y, ∑ w, F x y z w,
    fun x => ∑ y, ∑ z, ∑ w, F x y z w, fun _ _ => zero_lt_one, ?_, ?_, hS⟩
  · intro x χ z ψ
    simp only [div_one, mul_one]
    exact sum_le_sum fun y _ => sum_le_sum fun w _ => hF x y z w χ ψ
  · intro x χ
    exact (sum_comm (f := fun z y => ∑ w, F x y z w)).le

private theorem swap_pair {α : Type} [Fintype α] (F : α → α → α → α → ℝ) :
    (∑ x, ∑ y, ∑ z, ∑ w, F z w x y) = ∑ x, ∑ y, ∑ z, ∑ w, F x y z w := by
  have h (G : α × α → α × α → ℝ) :
      (∑ x, ∑ y, ∑ z, ∑ w, G (z,w) (x,y)) = ∑ x, ∑ y, ∑ z, ∑ w, G (x,y) (z,w) := by
    simpa only [Fintype.sum_prod_type] using
      (sum_comm (s := univ) (t := univ) (f := G)).symm
  exact h (fun a b => F a.1 a.2 b.1 b.2)

private theorem raise_envelope {p d : ℕ} [Fact p.Prime] [NeZero d] (ho : Odd p)
    (hd : ∃ k : ℕ, d = p ^ (k+1)) {B : ℝ} (h : Envelope d B) :
    Envelope (p*d) (6*(p-1:ℝ)/p^2 + 2*B/p) := by
  obtain ⟨F,hF₀,hF,hFS⟩ := higher_partial ho hd
  obtain ⟨G,hG₀,hG,hGS⟩ := lower_partial hd h
  refine ⟨fun x y z w => F x y z w + G x y z w + G z w x y, ?_, ?_⟩
  · intro x y z w χ ψ
    by_cases hxy : IsUnit x ∨ IsUnit y
    · by_cases hzw : IsUnit z ∨ IsUnit w
      · exact (hF x y z w χ ψ hxy hzw).trans
          ((le_add_of_nonneg_right (hG₀ x y z w)).trans (le_add_of_nonneg_right (hG₀ z w x y)))
      · rw [norm_kernel_flip]
        exact (hG z w x y ψ χ (not_or.mp hzw).1 (not_or.mp hzw).2).trans
          (le_add_of_nonneg_left (add_nonneg (hF₀ x y z w) (hG₀ x y z w)))
    · exact (hG x y z w χ ψ (not_or.mp hxy).1 (not_or.mp hxy).2).trans
        ((le_add_of_nonneg_left (hF₀ x y z w)).trans (le_add_of_nonneg_right (hG₀ z w x y)))
  · simp only [sum_add_distrib, Nat.cast_mul]
    rw [swap_pair G]
    exact (add_le_add (add_le_add hFS hGS) hGS).trans_eq (by ring)

private theorem higher_constant {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p) :
    6*(p-1:ℝ)/p^2 + 2*(11/10)/p ≤ factor p ∧ factor p ≤ 11/10 := by
  have ho := Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two (by omega))
  unfold factor
  rw [ite_eq_right (show ¬ p ≤ 7 by omega)]
  split_ifs with h₁ h₂
  · subst p; norm_num
  · subst p; norm_num
  · have hp' : (15:ℝ) ≤ p := by exact_mod_cast (show 15 ≤ p by omega)
    have h0 : (0:ℝ) < p := by linarith
    refine ⟨?_,by norm_num⟩
    field_simp
    nlinarith

private theorem all_envelopes {p : ℕ} [Fact p.Prime] (hp : 11 ≤ p)
    (h : Envelope p (11/10)) (k : ℕ) : Envelope (p^(k+1)) (11/10) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simp only [pow_succ' p (k+1)]
    have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    exact (raise_envelope ho ⟨k,rfl⟩ ih).mono ((higher_constant hp).1.trans (higher_constant hp).2)

/-- Uniform local certificate for every exponent at least two. -/
theorem higher_cert {p d : ℕ} [Fact p.Prime] [NeZero (p*d)] (hp : 11 ≤ p)
    (hd : ∃ k : ℕ, d = p ^ (k+1)) (h : Envelope p (11/10)) :
    Cert (p*d) (factor p) := by
  obtain ⟨k,rfl⟩ := hd
  have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  have hd := all_envelopes hp h k
  exact ((raise_envelope ho ⟨k,rfl⟩ hd).mono (higher_constant hp).1).cert

end A36.Mirror
