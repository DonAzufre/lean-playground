module

public import LeanPlayground.E17.GridBalance
public import LeanPlayground.E17.GridSupport
public import LeanPlayground.E17.GridStrict
import Mathlib.Tactic.LinearCombination

/-!
# A cycle identity forced by a missing pair

Suppose one side has the six off-diagonal labels. On each active
unordered edge the two orientations have the same relative weights
on the two sides. Any nonempty proper support on the other side also
forces a three-cycle identity. The identity propagates through every
local refinement, even at a node with all nine labels on one side.
-/
@[expose] public noncomputable section
namespace E17.Grid
variable {p q : W}

def Cycle (p : W) : Prop :=
  p (0,1)*p (1,2)*p (2,0) = p (1,0)*p (2,1)*p (0,2)

theorem all_entries (q : W) : mask q = 511 ↔ ∀ x : G, q x ≠ 0 := by
  have hh : ∀ x : G, (511:ℕ).testBit (idx x) = true := by decide
  constructor
  · intro h x
    rw [← hit, h]
    exact hh x
  intro h
  exact mask_ext (by decide) fun x => iff_of_true (hh x) (h x)

private theorem rotate {i j k : Fin 3} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (h : p (i,j)*p (j,k)*p (k,i) = p (j,i)*p (k,j)*p (i,k)) : Cycle p := by
  unfold Cycle
  have all : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) ∨
      (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by decide
  rcases all i j k a b c with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    simp only [mul_assoc, mul_left_comm, mul_comm] at h ⊢ <;> first | exact h | exact h.symm

private theorem partial_cycle (h : Plan p q) (hp : Six p)
    (hn : mask q ≠ 0) (hf : mask q ≠ 511) : Cycle p := by
  obtain ⟨i,j,k,a,b,c,u,_,w,z,v⟩ := hp.small h.support hn hf
  have hj : p (j,j) = 0 := by by_contra hm; exact (hp j j).mp hm rfl
  have e := h.ratio hp a
  have f : p (i,k) * q (j,j) = p (j,k) * q (i,j) :=
    h.transpose.across k j i j c.symm a (by simp [w]) (by simp [hj])
  have g : p (k,i) * q (j,j) = p (k,j) * q (j,i) :=
    h.across k j i j c.symm a (by simp [z]) (by simp [hj])
  apply rotate a b c
  apply mul_right_cancel₀ (mul_ne_zero u v)
  linear_combination p (i,k)*p (k,j)*q (j,j)*e - p (i,j)*p (k,i)*q (j,j)*f +
    p (i,j)*p (i,k)*q (j,j)*g

private theorem cycle_transfer {u v : W}
    (h : ∀ i j : Fin 3, i ≠ j → u (i,j)*v (j,i) = u (j,i)*v (i,j))
    (hn : u (0,1) ≠ 0 ∧ u (1,2) ≠ 0 ∧ u (2,0) ≠ 0)
    (hu : Cycle u) : Cycle v := by
  have he := congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (h 0 1 (by decide)) (h 1 2 (by decide))) (h 2 0 (by decide))
  unfold Cycle at *
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hn.1 hn.2.1) hn.2.2)
  calc
    _ = (u (1,0)*v (0,1) * (u (2,1)*v (1,2))) * (u (0,2)*v (2,0)) := by rw [hu]; ring
    _ = _ := by rw [← he]; ring

private theorem send_cycle (h : Plan p q) (hp : Six p) (hc : Cycle p) : Cycle q :=
  cycle_transfer (fun _ _ a => h.ratio hp a)
    ⟨(hp _ _).mpr (by decide), (hp _ _).mpr (by decide), (hp _ _).mpr (by decide)⟩ hc

/-- The two cyclic permutation products coincide when the other side
has all nine words. -/
theorem Plan.cycle (h : Plan p q) (hp : Six p) (hq : mask q = 511) : Cycle q := by
  induction h with
  | @leaf p q _ _ h =>
    have hn := (all_entries q).mp hq
    rcases h with h|⟨_,_,y,y',_,_,_,hy,_⟩
    · exact ((h (0,1) (1,0) ((hp _ _).mpr (by decide)) (hn _)).elim
        (by decide : (0:Fin 3) ≠ 1) (by decide : (1:Fin 3) ≠ 0)).elim
    · have hh : ∀ z, z = y ∨ z = y' := fun z => (hy _).mp (hn z)
      have := hh (0,0)
      have := hh (1,1)
      have := hh (2,2)
      grind
  | @left p r q h g ih ig =>
    have h' := h.left g
    have hw : Wide q := fun i => (all_entries q).mp hq (i,i)
    rcases hp.shrink hw h'.support h.support g.support
        (mask_add h.nonneg.1 g.nonneg.1).symm with he|he
    · exact ih ((six_iff _).mpr (he.trans hp.mask_eq)) hq
    · exact ig ((six_iff _).mpr (he.trans hp.mask_eq)) hq
  | @right p q r h g ih ig =>
    by_cases he : mask q = 511
    · have eqn := (all_entries _).mp he
      apply send_cycle (h.right g) hp
      apply cycle_transfer (u := q) (fun i j a => ?_) ⟨eqn _,eqn _,eqn _⟩ (ih hp he)
      rw [mul_comm, mul_comm (q (j,i)), ← h.ratio hp a]
    by_cases hz : mask q = 0
    · rw [(mask_eq_zero _).mp hz, zero_add] at hq ⊢
      exact ig hp hq
    exact send_cycle (h.right g) hp (partial_cycle h hp hz he)

end E17.Grid
