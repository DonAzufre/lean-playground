module

public import LeanPlayground.E17.Forms
public import LeanPlayground.E17.Protocol
public import LeanPlayground.E17.MergeEffect

/-!
# Columns supported in a product of coordinate subsets

Each coordinate has its own injection, common to all columns in the
branch. The amplitudes on the surviving words are unrestricted.
-/
@[expose] public noncomputable section
namespace E17.Box
open Matrix
open scoped Classical

variable {d c : ℕ} {J H : Type}

def keep (f : Fin c ↪ Fin d) (A : Matrix J (Fin d × H) ℂ) : Matrix J (Fin c × H) ℂ :=
  Matrix.of fun i x => A i (f x.1, x.2)

def slice (x : Fin d) (A : Matrix J (Fin d × H) ℂ) : Matrix J H ℂ :=
  Matrix.of fun i y => A i (x,y)

def outside (f : Fin c ↪ Fin d) : Finset (Fin d) :=
  Finset.univ.filter fun y => y ∉ Set.range f

end E17.Box

namespace E17.Box
open Matrix

def BoxLabels (d c : ℕ) : ℕ → Type
  | 0 => Unit
  | n+1 => (Fin c ↪ Fin d) × BoxLabels d c n

def inside {d c : ℕ} : (n : ℕ) → BoxLabels d c n → word d n → Prop
  | 0, _, _ => True
  | n+1, f, x => x.1 ∈ Set.range f.1 ∧ inside n f.2 x.2

/-- Alice's first instrument restricts each coordinate to c symbols.
Bob's immediate response and all later interactions are unrestricted. -/
def Front (d c n k : ℕ) (s : ℝ) : Prop :=
  ∃ (J I L : Type) (_ : Fintype J) (_ : DecidableEq J) (_ : Fintype I) (_ : Fintype L)
    (A : I → Matrix J (word d n) ℂ) (B : I → L → Matrix J (word d n) ℂ)
    (t : I → L → ℝ),
    Complete A ∧ (∀ i, Complete (B i)) ∧
    (∀ i, ∃ f : BoxLabels d c n, ∀ a x, ¬ inside n f x → A i a x = 0) ∧
    (∀ i l, Score k (act (A i) (B i l) (copies d n)) (t i l)) ∧
    s = ∑ i, ∑ l, t i l

def frontBlock (d c n k : ℕ) (δ : ℝ) : Prop :=
  ∃ s : ℝ, Front d c n k s ∧ (2:ℝ)^k * (1-δ) ≤ s

theorem Front.score {d c n k : ℕ} {s : ℝ} (h : Front d c n k s) : Score k (copies d n) s := by
  obtain ⟨J,I,L,_,_,_,_,A,B,t,ha,hb,_,ht,rfl⟩ := h
  exact Score.round ha hb ht

end E17.Box

namespace E17.Box
open Matrix

/-- Upper bound on the score after one specified Alice outcome, normalized
by its mass for the maximally mixed local input. -/
def Bound {H : Type} [Fintype H] [DecidableEq H] (k : ℕ) (R : Bi H)
    (T : H → Prop) (b : ℝ) : Prop :=
  ∀ {J L : Type} [Fintype J] [DecidableEq J] [Fintype L]
    (A : Matrix J H ℂ) (B : L → Matrix J H ℂ), (∀ i x, ¬ T x → A i x = 0) →
    Complete B → ∀ s : L → ℝ, (∀ l, Score k (act A (B l) R) (s l)) →
    ∑ l, s l ≤ b * hs2 A / (Fintype.card H : ℝ)

end E17.Box
