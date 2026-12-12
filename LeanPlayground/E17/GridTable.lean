module

public import LeanPlayground.E17.GridTableData

/-!
# A union-closed table of supports for two qutrit pairs

Bit `3*i+j` of a mask records whether the word `(i,j)` is occupied.
The generated lists just propose a relation on these masks. A kernel
check verifies exchange and union closure row by row. The empty left
support permits every right support and is handled separately.
-/
@[expose] public section
namespace E17.Grid
open Table

def bitmap : List ℕ → ℕ
  | [] => 0
  | i :: l => (1 <<< i) ||| bitmap l

def bits (i : ℕ) : ℕ :=
  if i = 0 then 2^512 - 1 else bitmap (row i)

def ok (a b : ℕ) : Prop := a < 512 ∧ b < 512 ∧ (bits a).testBit b

instance (a b : ℕ) : Decidable (ok a b) :=
  inferInstanceAs (Decidable (a < 512 ∧ b < 512 ∧ (bits a).testBit b))

private def check (i : ℕ) : Bool :=
  let l := row i
  l.all fun b => (bits b).testBit i &&
    l.all fun c => (bits i).testBit (b ||| c)

private theorem verified : ∀ i : Fin 512, i.val ≠ 0 → check i.val = true := by
  decide +kernel

theorem ok_zero (b : ℕ) (hb : b < 512) : ok 0 b := by
  have h : ∀ i : Fin 512, ok 0 i.val := by decide +kernel
  exact h ⟨b,hb⟩

private theorem ok_right (b : ℕ) (hb : b < 512) : ok b 0 := by
  have h : ∀ i : Fin 512, ok i.val 0 := by decide +kernel
  exact h ⟨b,hb⟩

private theorem bitmap_mem (b : ℕ) (l : List ℕ) : (bitmap l).testBit b = true ↔ b ∈ l := by
  induction l with
  | nil => simp [bitmap]
  | cons i l ih =>
    rw [bitmap, Nat.testBit_or, Bool.or_eq_true, ih, List.mem_cons, Nat.shiftLeft_eq,
      Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm (a := i)]

private theorem cover {a b : ℕ} (ha : a ≠ 0) (h : ok a b) :
    (bits b).testBit a = true ∧ ∀ c, ok a c → (bits a).testBit (b ||| c) = true := by
  have v := verified ⟨a,h.1⟩ ha
  change check a = true at v
  unfold check at v
  dsimp only at v
  have hm : bitmap (row a) = bits a := by rw [bits, ite_eq_right ha]
  have mem : ∀ i, ok a i → i ∈ row a := by
    intro i hi
    rw [← bitmap_mem, hm]
    exact hi.2.2
  obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp v _ (mem b h))
  exact ⟨hs, fun c hc => List.all_eq_true.mp ht _ (mem c hc)⟩

theorem ok_swap {a b : ℕ} (h : ok a b) : ok b a := by
  by_cases ha : a = 0
  · rw [ha]
    exact ok_right b h.2.1
  exact ⟨h.2.1,h.1,(cover ha h).1⟩

theorem ok_union {a b c : ℕ} (h : ok a b) (h' : ok a c) : ok a (b ||| c) := by
  have hi : b ||| c < 512 := Nat.or_lt_two_pow (n := 9) h.2.1 h'.2.1
  by_cases ha : a = 0
  · rw [ha]
    exact ok_zero _ hi
  exact ⟨h.1,hi,(cover ha h).2 c h'⟩

end E17.Grid
