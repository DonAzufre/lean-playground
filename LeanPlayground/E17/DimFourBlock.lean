module

public import LeanPlayground.E17.DimFourData

/-! # Signed vertex counts after partial transposition

An entry outside an incidence class is zero before transposition.
After exchanging the masked indices the incidence counts on these
indices have the opposite sign. This reduces the certificate to
blocks of size at most fifteen.
-/
@[expose] public noncomputable section
namespace E17.DimFour

def key (s : Mask3) (x : Tri Edge) : ℕ :=
  (((sig (pick s x (0,0,0)) : ℤ) - sig (pick s (0,0,0) x)) + 300).toNat

/-- Entries between distinct vertex incidence classes vanish. -/
def Blocks (A : IntOp) : Prop := ∀ x y, sig x ≠ sig y → A x y = 0

theorem guard_blocks (A : IntOp) : Blocks (guard A) := by
  intro x y h
  simp [guard, h]

/-- Both signed combinations vanish between different masked classes. -/
theorem zero (s : Mask3) {A B : IntOp} (ha : Blocks A) (hb : Blocks B)
    (b : Bool) (x y : Tri Edge) (h : key s x ≠ key s y) : iBoth s A B b x y = 0 := by
  have hn : sig (pick s x y) ≠ sig (pick s y x) := by
    intro he
    apply h
    apply congrArg Int.toNat
    obtain ⟨p, q, r⟩ := s
    have he' : (sig (pick (p,q,r) x y) : ℤ) = sig (pick (p,q,r) y x) := by exact_mod_cast he
    cases p <;> cases q <;> cases r <;> simp only [pick, Bool.false_eq_true, ↓reduceIte,
      sig, Nat.cast_add] at he' ⊢ <;> linear_combination he'
  simp [iBoth, ha _ _ hn, hb _ _ hn]

theorem start_blocks : Blocks g0 := by
  intro u v huv
  simp [g0, iScale, guard_blocks iKernel u v huv]

theorem end_blocks (d : ℕ) : Blocks (iScale d iUnit) := by
  intro u v huv
  have hne : u ≠ v := fun he => huv (congrArg sig he)
  simp [iScale, iUnit, hne]

end E17.DimFour
