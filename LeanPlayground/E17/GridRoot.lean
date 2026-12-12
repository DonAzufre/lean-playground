module

public import LeanPlayground.E17.GridBalance
public import LeanPlayground.E17.GridSupport
public import LeanPlayground.E17.GridCases

/-!
# Ruling out a full root by uniqueness of the missing permutation

At a node where one side has full support the other side can have
neither nine nor eight occupied columns. For a split on that other
side the support table then leaves only empty and six-column children.
Uniqueness forces any two nonempty such children to have the same mask.
-/

@[expose] public noncomputable section
namespace E17.Grid

/-- A support missing at least two positions. -/
def Proper (p : W) : Prop :=
  mask p ≠ 511 ∧ ¬ ∃ x : G, ∀ z, p z ≠ 0 ↔ z ≠ x

/-- A full support on either side excludes both full and eight-point supports
on the opposite side. -/
def Stable (p q : W) : Prop :=
  (mask q = 511 → Proper p) ∧ (mask p = 511 → Proper q)

/-- With a fixed full partner, the missing permutation is unique. -/
def UniqueSix : Prop :=
  ∀ p r q : W, Plan p q → Plan r q → mask q = 511 →
    (∃ e : Equiv.Perm (Fin 3), ∀ i j, p (i,e j) ≠ 0 ↔ i ≠ j) →
    (∃ e : Equiv.Perm (Fin 3), ∀ i j, r (i,e j) ≠ 0 ↔ i ≠ j) → mask p = mask r

variable {p q r : W}

private theorem full_nz (h : mask p = 511) (x : G) : p x ≠ 0 := by
  rw [← hit, h, ← mask_one, hit]
  exact one_ne_zero

private theorem proper_zero (h : mask p = 0) : Proper p := by
  refine ⟨h ▸ by decide, ?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨y,hy⟩ := (show ∀ x : G, ∃ y : G, y ≠ x by decide) x
  exact (hx y).mpr hy (congrFun ((mask_eq_zero p).mp h) y)

private theorem Proper.of_mask (hp : Proper p) (he : mask q = mask p) : Proper q := by
  refine ⟨fun h => hp.1 (he.symm.trans h), ?_⟩
  rintro ⟨x,hx⟩
  apply hp.2
  refine ⟨x,fun z => ?_⟩
  rw [← hit, ← he, hit, hx]

private theorem proper_null (h : Null p q) (hq : mask q = 511) : Proper p := by
  apply proper_zero
  apply (mask_eq_zero p).mpr
  funext x
  by_contra hx
  obtain ⟨y,h₁,h₂⟩ := (show ∀ x : G, ∃ y : G, x.1 ≠ y.1 ∧ x.2 ≠ y.2 by decide) x
  exact (h x y hx (full_nz hq y)).elim h₁ h₂

private theorem pair_not_full {x y : G} (h : ∀ z, p z ≠ 0 ↔ z = x ∨ z = y) :
    mask p ≠ 511 := by
  intro hp
  obtain ⟨z,h₁,h₂⟩ := (show ∀ x y : G, ∃ z : G, z ≠ x ∧ z ≠ y by decide) x y
  exact ((h z).mp (full_nz hp z)).elim h₁ h₂

private theorem proper_sum (uniq : UniqueSix) (h : Plan p q) (g : Plan r q)
    (hp : Proper p) (hr : Proper r) (hq : mask q = 511) : Proper (p+r) := by
  have hs := (mask_add h.nonneg.1 g.nonneg.1)
  have ha := h.support
  have hb := g.support
  rw [hq] at ha hb
  rcases full_cases ha with hz|hf|hx|he
  · exact hr.of_mask (by rw [hs,hz,Nat.zero_or])
  · exact (hp.1 hf).elim
  · rcases full_cases hb with hz|hf|hy|he
    · exact hp.of_mask (by rw [hs,hz,Nat.or_zero])
    · exact (hr.1 hf).elim
    · exact hp.of_mask (by rw [hs,uniq p r q h g hq hx hy,Nat.or_self])
    · exact (hr.2 he).elim
  · exact (hp.2 he).elim

private theorem stable_sum (uniq : UniqueSix) (h : Plan p q) (g : Plan r q)
    (ih : Stable p q) (ig : Stable r q) : Stable (p+r) q := by
  have hz := fun hq => proper_sum uniq h g (ih.1 hq) (ig.1 hq) hq
  refine ⟨hz,fun he => ⟨fun hq => (hz hq).1 he, ?_⟩⟩
  rintro ⟨x,hx⟩
  rw [mask_add h.nonneg.1 g.nonneg.1] at he
  rcases eight_right hx h.swap.support g.swap.support he with a|b
  · exact (ih.2 a).2 ⟨x,hx⟩
  · exact (ig.2 b).2 ⟨x,hx⟩

theorem stable (uniq : UniqueSix) (h : Plan p q) : Stable p q := by
  induction h with
  | leaf _ _ hl =>
    rcases hl with hn|⟨_,_,_,_,_,_,hp,hq,_⟩
    · exact ⟨proper_null hn,proper_null (fun x y hx hy => (hn y x hy hx).imp Eq.symm Eq.symm)⟩
    exact ⟨fun h => (pair_not_full hq h).elim,fun h => (pair_not_full hp h).elim⟩
  | left h g ih ig => exact stable_sum uniq h g ih ig
  | right h g ih ig =>
    have hs := stable_sum uniq h.swap g.swap (And.symm ih) (And.symm ig)
    exact And.symm hs

/-- The table permits eight and nine occupied entries against a full
partner. The strengthened induction excludes both cases. -/
theorem six_or_zero_of_full (uniq : UniqueSix) (h : Plan p q) (hq : mask q = 511) :
    p = 0 ∨ ∃ e : Equiv.Perm (Fin 3), ∀ i j, p (i,e j) ≠ 0 ↔ i ≠ j := by
  have hp := (stable uniq h).1 hq
  have ht := h.support
  rw [hq] at ht
  rcases full_cases ht with hz|hf|hs|he
  · exact .inl ((mask_eq_zero p).mp hz)
  · exact (hp.1 hf).elim
  · exact .inr hs
  · exact (hp.2 he).elim

theorem no_root (uniq : UniqueSix) : ¬ Plan (fun _ => 1) (fun _ => 1) :=
  fun h => ((stable uniq h).1 mask_one).1 mask_one

end E17.Grid
