module

public import LeanPlayground.E17.Basic

/-! The local basis of a block of copies is a product, including a trivial
register at block length zero. Bundling its finite enumeration makes all the
successor equations definitional, even for the matrix multiplications. -/

@[expose] public noncomputable section
namespace E17

structure Register where
  basis : Type
  [fin : Fintype basis]
  [dec : DecidableEq basis]

instance : CoeSort Register Type := ⟨Register.basis⟩
attribute [instance] Register.fin Register.dec

def word (d : ℕ) : ℕ → Register
  | 0 => { basis := Unit }
  | n + 1 => { basis := Fin d × word d n }

theorem word_card (d n : ℕ) : Fintype.card (word d n) = d ^ n := by
  induction n with
  | zero => exact (Fintype.card_unit.trans (pow_zero d).symm)
  | succ n ih =>
    change Fintype.card (Fin d × word d n) = _
    rw [Fintype.card_prod, Fintype.card_fin, ih, pow_succ']

def trivialPair : Bi Unit := 1

def copies (d : ℕ) : (n : ℕ) → Bi (word d n)
  | 0 => trivialPair
  | n + 1 => par (rho d) (copies d n)

theorem copies_zero (d : ℕ) : copies d 0 = trivialPair := rfl
theorem copies_succ (d n : ℕ) : copies d (n+1) = par (rho d) (copies d n) := rfl

end E17
