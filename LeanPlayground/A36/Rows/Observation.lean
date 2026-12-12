module

public import LeanPlayground.A36.Rows.Size
public import LeanPlayground.A36.Flags.EvenBound
public import LeanPlayground.A36.Flags.SparseBound

/-!
# Bounds on one spatial row after previous observations vanish

Keep the evenness constraint for the zero row. For every other
row we use the quadratic trace bound with the inherited sparsity.
-/

@[expose] public noncomputable section

namespace A36.Rows

open Finset ThreePrime

variable {m p : ℕ} [NeZero m] [NeZero p] [NeZero (m*p)]

abbrev Vec (n : ℕ) := ZMod n → ℂ

def observe (i : ZMod p) : Vec (m*p) →ₗ[ℂ] Vec m where
  toFun f x := f (pos i x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def joint (S T : Finset (ZMod (m*p))) (v : Vec (m*p)) : Prop :=
  (∀ j, v (-j) = v j) ∧ (∀ j, v j ≠ 0 → j ∈ S) ∧
    (∀ j, transform v j ≠ 0 → j ∈ T)

variable {S T : Finset (ZMod (m*p))} {a : ℕ}

omit [NeZero m] [NeZero p] in
theorem joint_sum {ι : Type} [Fintype ι] {f : ι → Vec (m*p)}
    (hh : ∀ i, joint S T (f i)) (c : ι → ℂ) : joint S T (∑ i, c i • f i) := by
  refine ⟨fun j => by simp only [Finset.sum_apply, Pi.smul_apply, (hh _).1], ?_, ?_⟩
  · intro j hj
    by_contra hn
    apply hj
    rw [Finset.sum_apply]
    exact sum_eq_zero fun i _ => by simp [not_ne_iff.mp (mt ((hh i).2.1 j) hn)]
  · intro j hj
    by_contra hn
    apply hj
    simp only [transform, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_assoc]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    rw [← mul_sum]
    exact mul_eq_zero_of_right _ (not_ne_iff.mp (mt ((hh i).2.2 j) hn))

theorem reflect_zero {v : Vec (m*p)} (h : joint S T v) {i : ZMod p}
    (hi : observe i v = 0) : observe (-i) v = 0 := by
  funext x
  change v (pos (-i) x) = 0
  have he (y : ZMod m) : v (pos (-i) (if i = 0 then -y else -y - 1)) = 0 := by
    rw [← neg_pos, h.1]
    exact congrFun hi y
  by_cases hz : i = 0
  · simpa [hz] using he (-x)
  simpa [hz] using he (-(x+1))

def ratio (m : ℕ) (k : ℕ) : ℝ := (k:ℝ)/(2*m-k)

def central (m x k : ℕ) : ℝ :=
  ((x:ℝ)*k + Real.sqrt ((m:ℝ)*x*k))/(2*m)

theorem observe_zero (hp : p.Prime) (ho : Odd m)
    (f : Fin a → Vec (m*p)) (hf : ∀ i, joint S T (f i))
    (hli : LinearIndependent ℂ (observe 0 ∘ f))
    (I : Finset (ZMod p)) (hI : ∀ i, ∀ j ∈ I, observe j (f i) = 0) :
    (a:ℝ) ≤ central m (row S 0).card (tiles T (#I+1)).card := by
  have he (i x) : f i (pos 0 (-x)) = f i (pos 0 x) := by
    rw [pos_zero_neg, (hf i).1]
  have h := Flags.even_bound ho (row S 0) (tiles T (#I+1)) _ hli he
    (fun i j hj => mem_filter.mpr ⟨mem_univ _,(hf i).2.1 _ hj⟩)
    (fun i => row_support hp (hf i).2.2 I (fun j hj => congrFun (hI i j hj)) 0)
  rw [Fintype.card_fin] at h
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [central, le_div_iff₀ (by positivity), mul_comm]
  exact h

theorem observe_bound {d : ℕ} (hp : p.Prime) (ho : Odd m) (h : Flags.Band S T d)
    (f : Fin a → Vec (m*p)) (hf : ∀ i, joint S T (f i)) (r : ZMod p)
    (hli : LinearIndependent ℂ (observe r ∘ f))
    (I : Finset (ZMod p)) (hI : ∀ i, ∀ j ∈ I, observe j (f i) = 0) :
    (a:ℝ) ≤ (row S r).card * ratio m (tiles T (#I+1)).card := by
  have hc : ((tiles T (#I+1)).card : ℝ) ≤ m := by
    exact_mod_cast (card_le_univ (tiles T (#I+1))).trans_eq (ZMod.card _)
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have ht := Flags.sparse_bound ho (row S r) (tiles T (#I+1)) (row_sparse h.sparse r) _ hli
    (fun i j hj => mem_filter.mpr ⟨mem_univ _,(hf i).2.1 _ hj⟩)
    (fun i => row_support hp (hf i).2.2 I (fun j hj => congrFun (hI i j hj)) r)
  rw [Fintype.card_fin] at ht
  rw [ratio, ← mul_div_assoc, le_div_iff₀ (by linarith), mul_comm]
  exact ht

end A36.Rows
