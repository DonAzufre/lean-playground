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

private def Blocks (A : IntOp) : Prop := ∀ x y, sig x ≠ sig y → A x y = 0

private theorem guard_blocks (A : IntOp) : Blocks (guard A) := by
  intro x y h
  simp [guard, h]

private theorem zero (s : Mask3) {A B : IntOp} (ha : Blocks A) (hb : Blocks B)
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

theorem step0_zero (b : Bool) (x y : Tri Edge) (h : key s0 x ≠ key s0 y) :
    iBoth s0 g1 g0 b x y = 0 := by
  apply zero s0 (guard_blocks _) _ b x y h
  intro u v huv
  simp [g0, iScale, guard_blocks iKernel u v huv]

theorem step1_zero (b : Bool) (x y : Tri Edge) (h : key s1 x ≠ key s1 y) :
    iBoth s1 g2 g1 b x y = 0 := zero _ (guard_blocks _) (guard_blocks _) b x y h

theorem step2_zero (b : Bool) (x y : Tri Edge) (h : key s2 x ≠ key s2 y) :
    iBoth s2 g3 g2 b x y = 0 := zero _ (guard_blocks _) (guard_blocks _) b x y h

theorem step3_zero (b : Bool) (x y : Tri Edge) (h : key s3 x ≠ key s3 y) :
    iBoth s3 g4 g3 b x y = 0 := by
  apply zero s3 _ (guard_blocks _) b x y h
  intro u v huv
  have hne : u ≠ v := fun he => huv (congrArg sig he)
  simp [g4, iScale, iUnit, hne]

end E17.DimFour
