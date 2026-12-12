module

public import LeanPlayground.A36.Rows.Observation
public import LeanPlayground.A36.Rows.Peel
public import LeanPlayground.A36.Rows.Order
public import LeanPlayground.A36.Rows.Reps
import Mathlib.Tactic.Linarith

/-! # The total dimension contributed by the noncentral rows -/

@[expose] public noncomputable section

namespace A36.Rows

open Finset

variable {m p : ℕ} [NeZero m] [NeZero p] [NeZero (m*p)]

def away : Vec (m*p) →ₗ[ℂ] (Reps p → Vec m) where
  toFun v i := observe i.val v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {S T : Finset (ZMod (m*p))} {d a : ℕ}

theorem away_zero (ho : Odd p) {v : Vec (m*p)} (h : joint S T v)
    (hz : away v = 0) (j : ZMod p) (hj : j ≠ 0) : observe j v = 0 := by
  obtain ⟨i,rfl|rfl⟩ := exists_repr ho j hj
  · exact congrFun hz i
  exact reflect_zero h (congrFun hz i)

theorem joint_ext (ho : Odd p) {v : Vec (m*p)} (h : joint S T v)
    (hz : away v = 0) (h0 : observe 0 v = 0) : v = 0 := by
  funext j
  obtain ⟨⟨i,x⟩,rfl⟩ := posEquiv.surjective j
  by_cases hi : i = 0
  · subst i
    exact congrFun h0 x
  exact congrFun (away_zero ho h hz i hi) x

private def previous (C : Finset (ZMod p)) (L : List (Reps p)) : Finset (ZMod p) :=
  C ∪ spread L

private theorem previous_card {C : Finset (ZMod p)} (hc : ∀ i ∈ C, i = 0)
    {I : List (Reps p)} (hi : I.Nodup) (j : ℕ) (hj : j < I.length) :
    (previous C (I.take j)).card = 2*j+C.card := by
  have hd : Disjoint C (spread (I.take j)) := by
    refine disjoint_left.mpr fun k hk => ?_
    rw [hc k hk]
    exact zero_not_mem_spread _
  rw [previous, card_union_of_disjoint hd, card_spread (I := I.take j) hi.take, List.length_take,
    min_eq_left hj.le, add_comm]

private theorem away_le {C : Finset (ZMod p)} (hc : ∀ i ∈ C, i = 0)
    (hp : p.Prime) (ho : Odd m) (H : Flags.Band S T d)
    (f : Fin a → Vec (m*p)) (hf : ∀ i, joint S T (f i))
    (hli : LinearIndependent ℂ (away ∘ f)) (hC : ∀ i, ∀ j ∈ C, observe j (f i) = 0)
    (I : List (Reps p)) (hi : I.Nodup) (hI : ∀ i, i ∈ I) :
    (a:ℝ) ≤ (I.mapIdx (fun j i => ((row S i.val).card:ℝ) *
      ratio m (tiles T (2*j+C.card+1)).card)).sum := by
  let P (v : Vec (m*p)) := ∃ c : Fin a → ℂ, v = ∑ i, c i • f i
  have hP (v) (hv : P v) : joint S T v ∧ ∀ j ∈ C, observe j v = 0 := by
    obtain ⟨c,rfl⟩ := hv
    exact ⟨joint_sum hf c,fun j hj => by simp [map_sum, fun i => hC i j hj]⟩
  have hli' : LinearIndependent ℂ f := LinearIndependent.of_comp away hli
  conv_lhs => rw [← Fintype.card_fin a]
  refine peel P (fun i : Reps p => observe i.val) I _ f hli' (fun c => ⟨c,rfl⟩) ?_ ?_
  · rintro _ ⟨c,rfl⟩ h
    have hz : (∑ i, c i • (away ∘ f) i) = 0 := by
      rw [show (∑ i, c i • (away ∘ f) i) = away (∑ i, c i • f i) by simp [map_sum]]
      exact funext fun i => h i (hI i)
    simp [Fintype.linearIndependent_iff.mp hli c hz]
  · intro j hj b g hg hprev hg'
    have hzero (k) (l) (hl : l ∈ previous C (I.take j)) : observe l (g k) = 0 := by
      rcases mem_union.mp hl with h | h
      · exact (hP _ (hg k)).2 l h
      obtain ⟨i,hi',rfl|rfl⟩ := mem_spread.mp h
      · exact hprev k i hi'
      exact reflect_zero (hP _ (hg k)).1 (hprev k i hi')
    have hh := observe_bound hp ho H g (fun k => (hP _ (hg k)).1) I[j].val hg'
      (previous C (I.take j)) hzero
    rwa [previous_card hc hi j hj] at hh

theorem noncentral {r : ℕ} (hr : p = 2*r+1)
    {C : Finset (ZMod p)} (hc : ∀ i ∈ C, i = 0)
    (hp : p.Prime) (ho : Odd m) (hop : Odd p) (H : Flags.Band S T d)
    (f : Fin a → Vec (m*p)) (hf : ∀ i, joint S T (f i))
    (hli : LinearIndependent ℂ (away ∘ f)) (hC : ∀ i, ∀ j ∈ C, observe j (f i) = 0) :
    (2:ℝ)*r*a ≤ ((S.card:ℝ)-(row S 0).card) *
      (∑ j ∈ range r, ratio m (tiles T (2*j+C.card+1)).card) := by
  obtain ⟨I,hi,hI,_,he⟩ := order
    (fun i : Reps p => ((row S i.val).card:ℝ))
    (fun j => ratio m (tiles T (2*j+C.card+1)).card)
  have hn : Fintype.card (Reps p) = r := by have := card_reps hop; omega
  rw [hn] at he
  have ht := (mul_le_mul_of_nonneg_left (away_le hc hp ho H f hf hli hC I hi hI)
    (Nat.cast_nonneg (α := ℝ) r)).trans he
  have hs := sum_reps hop (fun i => (row S i).card) (row_neg_card H.reflected)
  rw [row_card] at hs
  have heq : (S.card:ℝ) - (row S 0).card = 2 * ∑ i : Reps p, ((row S i.val).card:ℝ) := by
    rw [sub_eq_iff_eq_add', eq_comm]
    exact_mod_cast hs
  rw [heq,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (by norm_num)

end A36.Rows
