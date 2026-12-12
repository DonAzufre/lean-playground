module

public import LeanPlayground.E17.BoxSingle
public import LeanPlayground.E17.BoxAverage
public import LeanPlayground.E17.BellBank

/-!
# Collecting successes with a parallel first round

The same first-round instruments work for every continuation. After
learning which coordinates succeeded, the parties run the chosen protocol
for that number of retained pairs. An auxiliary register stores pairs that
have already been kept.
-/

@[expose] public noncomputable section
namespace E17.Box
open Matrix Weak
open scoped Kronecker ComplexOrder

variable {d c n k : ℕ} {p : ℝ}

private theorem complete_pair {I L H J U V : Type} [Fintype I] [Fintype L]
    [Fintype J] [Fintype V] [DecidableEq H] [DecidableEq U]
    {A : I → Matrix J H ℂ} {C : L → Matrix V U ℂ} (ha : Complete A) (hc : Complete C) :
    Complete (fun i : I × L => A i.1 ⊗ₖ C i.2) := by
  unfold Complete at *
  rw [Fintype.sum_prod_type, ← Matrix.one_kronecker_one (m := H) (n := U), ← ha, ← hc]
  simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  ext ⟨a,b⟩ ⟨x,y⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

private def Parallel (d c n k : ℕ) (p : ℝ) : Prop :=
  ∃ (I L : Type) (_ : Fintype I) (_ : Fintype L)
    (A : I → Matrix (word c n) (word d n) ℂ)
    (B : I → L → Matrix (word c n) (word d n) ℂ),
    Complete A ∧ (∀ i, Complete (B i)) ∧
    (∀ i, ∃ f : BoxLabels d c n, ∀ a x, ¬ inside n f x → A i a x = 0) ∧
    ∀ {H : Type} [Fintype H] [DecidableEq H] {T : Bi H} (v : ℕ → ℝ) (j : ℕ),
      (∀ i, Score k (par (copies c i) T) (v (j + i))) →
      ∃ t : I → L → ℝ, (∀ i j, Score k (par (act (A i) (B i j) (copies d n)) T) (t i j)) ∧
        (∑ i, ∑ l, t i l) = average p v n j

private theorem parallel_zero (d c k : ℕ) (p : ℝ) : Parallel d c 0 k p := by
  let a : Matrix Unit Unit ℂ := 1
  have ha : Complete (fun _ : Unit => a) := (complete_single _).mpr (by simp [a])
  refine ⟨Unit, Unit, inferInstance, inferInstance, fun _ => a, fun _ _ => a, ha,
    fun _ => ha, ?_, ?_⟩
  · intro i
    exact ⟨(), fun _ _ h => (h trivial).elim⟩
  · intro H _ _ T v j h
    refine ⟨fun _ _ => v j, ?_, by simp [average]⟩
    intro i l
    change Score k (par (act a a trivialPair) T) _
    have hid : act a a trivialPair = trivialPair := by simp [a, act, Matrix.kronecker]
    rw [hid]
    exact h 0

private theorem sum_pairs {I L U V : Type} [Fintype I] [Fintype L] [Fintype U] [Fintype V]
    (t : U → V → I → L → ℝ) :
    (∑ i : I × U, ∑ j : L × V, t i.2 j.2 i.1 j.1) =
      ∑ a, ∑ b, ∑ i, ∑ j, t a b i j := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

private theorem parallel_succ
    {I L : Type} [Fintype I] [Fintype L]
    {A : I → Matrix (Fin c) (Fin d) ℂ} {B : I → L → Matrix (Fin c) (Fin d) ℂ}
    (ha : Complete A) (hb : ∀ i, Complete (B i))
    (hs : ∀ i, ∃ f : Fin c ↪ Fin d, ∀ a x, x ∉ Set.range f → A i a x = 0)
    (trial : ∀ {H : Type} [Fintype H] [DecidableEq H] {T : Bi H} {k : ℕ} {u v : ℝ},
      Score k (par (rho c) T) u → Score k T v → ∃ t : I → L → ℝ,
      (∀ i j, Score k (par (act (A i) (B i j) (rho d)) T) (t i j)) ∧
      (∑ i, ∑ j, t i j) = p * u + (1 - p) * v)
    (tail : Parallel d c n k p) : Parallel d c (n + 1) k p := by
  obtain ⟨U, V, _, _, C, D, hC, hD, hS, ht⟩ := tail
  refine ⟨I × U, L × V, inferInstance, inferInstance,
    fun i => A i.1 ⊗ₖ C i.2, fun i j => B i.1 j.1 ⊗ₖ D i.2 j.2,
    complete_pair ha hC, fun i => complete_pair (hb i.1) (hD i.2), ?_, ?_⟩
  · rintro ⟨i, a⟩
    obtain ⟨f, hf⟩ := hs i
    obtain ⟨g, hg⟩ := hS a
    refine ⟨(f, g), ?_⟩
    intro u x hout
    change ¬ (x.1 ∈ Set.range f ∧ inside n g x.2) at hout
    change A i u.1 x.1 * C a u.2 x.2 = 0
    by_cases h : x.1 ∈ Set.range f
    · rw [hg _ _ (fun e => hout ⟨h, e⟩), mul_zero]
    · rw [hf _ _ h, zero_mul]
  · intro H _ _ T w j h
    have next_success (a : ℕ) :
        Score k (par (copies c a) (par (rho c) T)) (w (j + 1 + a)) := by
      rw [show j + 1 + a = j + (a + 1) by omega]
      exact (score_move _ _ _).mp ((score_assoc (rho c) (copies c a) T).mp (h (a + 1)))
    obtain ⟨u, hu, su⟩ := ht w (j + 1) next_success
    obtain ⟨v, hv, sv⟩ := ht w j h
    have branch (a : U) (b : V) := trial ((score_move _ _ _).mp (hu a b)) (hv a b)
    choose t hscore hsum using branch
    refine ⟨fun i j => t i.2 j.2 i.1 j.1, ?_, ?_⟩
    · rintro ⟨i, a⟩ ⟨j, b⟩
      change Score k (par (act (kronecker (A i) (C a)) (kronecker (B i j) (D a b))
        (par (rho d) (copies d n))) T) (t a b i j)
      rw [act_par]
      exact (score_assoc _ _ _).mpr (hscore a b i j)
    · rw [sum_pairs t]
      simp only [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, su, sv, average]

/-- An arbitrary attainable payoff for each possible number of successes
gives an attainable binomial average under the first-round restriction. -/
theorem collect_adaptive {d c n k : ℕ} (hc : 2 ≤ c) (hd : c < d)
    {v : ℕ → ℝ} (hs : ∀ j, Score k (copies c j) (v j)) :
    Front d c n k (average (((c : ℝ) - 1) / (d - 1)) v n 0) := by
  have hp : Parallel d c n k (((c : ℝ) - 1) / (d - 1)) := by
    obtain ⟨_, _, _, _, A, B, ha, hb, hbox, ht⟩ := single hc hd
    induction n with
    | zero => exact parallel_zero _ _ _ _
    | succ n ih => exact parallel_succ ha hb hbox ht ih
  obtain ⟨I, L, _, _, A, B, ha, hb, hbox, ht⟩ := hp
  have h (i : ℕ) : Score k (par (copies c i) trivialPair) (v (0 + i)) := by
    rw [zero_add]
    exact (score_unit_right _).mpr (hs i)
  obtain ⟨t, ht, he⟩ := ht v 0 h
  exact ⟨word c n, I, L, inferInstance, inferInstance, inferInstance, inferInstance,
    A, B, t, ha, hb, hbox, fun i j => (score_unit_right _).mp (ht i j), he.symm⟩

end E17.Box
