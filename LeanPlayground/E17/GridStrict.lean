module

public import LeanPlayground.E17.GridBalance
public import LeanPlayground.E17.GridMinor
public import LeanPlayground.E17.GridSix
public import LeanPlayground.E17.GridSupport

/-!
# Strict minor inequalities at the six-word support

When a diagonal is missing, the other two form a rank-one square
by balance of two orientations. When all diagonals are present, at
least one child of an Alice split retains her full support. At a Bob
split the two child ratios agree because Alice's weights are fixed.
-/
@[expose] public noncomputable section
namespace E17.Grid
variable {p q r : W} {i j k : Fin 3}

private theorem diagonal_zero (hp : Six p) (i : Fin 3) : p (i,i) = 0 := by
  by_contra h
  exact (hp i i).mp h rfl

theorem Plan.ratio (h : Plan p q) (hp : Six p) (a : i ≠ j) :
    p (i,j) * q (j,i) = p (j,i) * q (i,j) :=
  h.equal i j j i a a.symm (by rw [diagonal_zero hp,zero_mul]) (by rw [diagonal_zero hp,zero_mul])

private theorem cross_ratio (h : Plan p q) (g : Plan p r) (hp : Six p) (a : i ≠ j) :
    q (i,j)*r (j,i) = r (i,j)*q (j,i) := by
  apply mul_left_cancel₀ ((hp j i).mpr a.symm)
  rw [← mul_assoc, ← mul_assoc, ← h.ratio hp a, ← g.ratio hp a]
  ring

private theorem square (h : Plan p q) (hp : Six p) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (hk : q (k,k) = 0) : q (i,j) * q (j,i) = q (i,i) * q (j,j) := by
  obtain ⟨hi,_,hj,_⟩ := hp.miss h.support a b c hk
  have h₁ : p (i,k) * q (j,j) = p (j,k) * q (i,j) := by
    apply h.transpose.across k j i j c.symm a
    · exact mul_eq_zero_of_right _ hj
    · exact mul_eq_zero_of_left (diagonal_zero hp j) _
  have h₂ : p (i,k) * q (j,i) = p (j,k) * q (i,i) := by
    apply h.transpose.across k i i j b.symm a
    · exact mul_eq_zero_of_left (diagonal_zero hp i) _
    · exact mul_eq_zero_of_right _ hi
  apply mul_left_cancel₀ ((hp j k).mpr c)
  rw [← mul_assoc, ← mul_assoc, ← h₁, ← h₂]
  ring

private theorem narrow (h : Plan p q) (hp : Six p) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (hw : ¬ Wide q) : Margin q i j k := by
  have bad : q (i,i) ≠ 0 → q (j,j) ≠ 0 → q (k,k) ≠ 0 → False := by
    intro hi hj hk
    apply hw
    intro t
    have ht : t = i ∨ t = j ∨ t = k := by omega
    rcases ht with rfl | rfl | rfl <;> assumption
  refine ⟨?_,fun hi hj hk => (bad hi hj hk).elim⟩
  by_cases hi : q (i,i) = 0
  · have hh := hp.miss h.support c a.symm b.symm hi
    rw [hi, hh.1, zero_mul, mul_zero]
  by_cases hj : q (j,j) = 0
  · have hh := hp.miss h.support b a c.symm hj
    rw [hj, hh.1, zero_mul, mul_zero]
  exact (square h hp a b c (not_ne_iff.mp (bad hi hj))).le

private theorem not_leaf (hp : Six p) (hw : Wide q) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (h : Null p q ∨ Pair p q) : False := by
  rcases h with h|⟨x,y,_,_,_,_,hs,_⟩
  · exact (h (i,j) (k,k) ((hp i j).mpr a) (hw k)).elim b c
  have h₁ := (hs (i,j)).mp ((hp i j).mpr a)
  have h₂ := (hs (j,i)).mp ((hp j i).mpr a.symm)
  have h₃ := (hs (i,k)).mp ((hp i k).mpr b)
  grind

theorem Plan.margin (h : Plan p q) (hp : Six p) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    Margin q i j k := by
  induction h with
  | @leaf p q hp' hq h =>
    by_cases hw : Wide q
    · exact (not_leaf hp hw a b c h).elim
    · exact narrow (.leaf hp' hq h) hp a b c hw
  | @left p r q h g ih ig =>
    by_cases hw : Wide q
    · rcases hp.shrink hw (h.left g).support h.support g.support
        (mask_add h.nonneg.1 g.nonneg.1).symm with he|he
      · exact ih ((six_iff _).mpr (he.trans hp.mask_eq))
      · exact ig ((six_iff _).mpr (he.trans hp.mask_eq))
    · exact narrow (h.left g) hp a b c hw
  | right h g ih ig =>
    exact (ih hp).add (ig hp) h.nonneg.2 g.nonneg.2 (cross_ratio h g hp a)
      (hp.diag h.support a b c) (hp.diag g.support a b c)

end E17.Grid
