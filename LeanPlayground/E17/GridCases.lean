module

public import LeanPlayground.E17.GridTable
public import LeanPlayground.E17.GridMask

/-!
# Supports adjacent to a fully occupied grid

The table leaves just two nontrivial shapes opposite all nine columns.
If one point is missing, a compatible support containing that point
has to be full.
-/
@[expose] public noncomputable section
namespace E17.Grid

private def perm : Fin 6 → Equiv.Perm (Fin 3)
  | 0 => Equiv.refl _
  | 1 => Equiv.swap 0 1
  | 2 => Equiv.swap 1 2
  | 3 => Equiv.swap 0 2
  | 4 => Equiv.addLeft 1
  | _ => Equiv.addLeft 2

private theorem full_check : ∀ a : Fin 512, ok a.val 511 →
    a.val = 0 ∨ a.val = 511 ∨
    (∃ t : Fin 6, ∀ i j : Fin 3, a.val.testBit (idx (i,perm t j)) = true ↔ i ≠ j) ∨
    (∃ x : G, ∀ z : G, a.val.testBit (idx z) = true ↔ z ≠ x) := by
  decide +kernel

theorem full_cases {p : W} (h : ok (mask p) 511) :
    mask p = 0 ∨ mask p = 511 ∨
    (∃ e : Equiv.Perm (Fin 3), ∀ i j, p (i,e j) ≠ 0 ↔ i ≠ j) ∨
    (∃ x : G, ∀ z, p z ≠ 0 ↔ z ≠ x) := by
  rcases full_check ⟨mask p,mask_lt p⟩ h with h | h | ⟨t,ht⟩ | ⟨x,hx⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨perm t,fun i j => (hit _).symm.trans (ht i j)⟩))
  · exact .inr (.inr (.inr ⟨x,fun z => (hit z).symm.trans (hx z)⟩))

private def eight (x : G) : ℕ := 511 ^^^ (2 ^ idx x)

private theorem eight_check : ∀ x : G, ∀ a : Fin 512, ok (eight x) a.val →
    a.val.testBit (idx x) = true → a.val = 511 := by
  decide +kernel

theorem eight_right {p : W} {x : G} (hp : ∀ z, p z ≠ 0 ↔ z ≠ x)
    {a b : ℕ} (ha : ok (mask p) a) (hb : ok (mask p) b) (he : a ||| b = 511) :
    a = 511 ∨ b = 511 := by
  have hm : mask p = eight x := by
    refine mask_ext ((show ∀ y : G, eight y < 512 by decide) x) fun z => ?_
    rw [hp]
    exact (show ∀ y z : G, (eight y).testBit (idx z) = true ↔ z ≠ y by decide) x z
  rw [hm] at ha hb
  have ht : (a ||| b).testBit (idx x) = true := by
    rw [he,show (511:ℕ) = 2^9-1 by decide,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (idx_lt x)
  rw [Nat.testBit_or,Bool.or_eq_true] at ht
  exact ht.imp (eight_check x ⟨a,ha.2.1⟩ ha) (eight_check x ⟨b,hb.2.1⟩ hb)

end E17.Grid
