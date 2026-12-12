module

public import LeanPlayground.E17.TwoBasic

/-!
# The filtered entries for two qutrit pairs

The diagonal filters contribute Bob's two amplitudes. Each unfiltered
site contributes its signed antisymmetric entry divided by six. The
orientation signs cancel except on the branch where a repeated letter
annihilates one of the two antisymmetric entries.
-/

@[expose] public noncomputable section
namespace E17.Two
open Matrix

private def edge (p q r s : Fin 3) : ℤ :=
  (if p = r ∧ q = s then 1 else 0) - (if p = s ∧ q = r then 1 else 0)

private def sign (i : Fin 3) (t : Fin 2) : ℤ := if i = 0 ∨ t = 0 then 1 else -1

private def raw (p q r s : H) : ℤ :=
  edge p.1 q.1 r.1 s.1 * edge p.2.1 q.2.1 r.2.1 s.2.1

private theorem oriented : ∀ (j i : Fin 3) (l t u : Fin 2),
    sign i t * raw (x j i t) (y j i l t) (x j i u) (y j i l u) * sign i u =
      if i = 0 ∧ l = 1 then 0 else 1 := by decide +kernel

private theorem distinct : ∀ (j i : Fin 3) (t : Fin 2),
    (x j i t).1 ≠ (x j i t).2.1 := by decide +kernel

private theorem copies_entry (p q r s : H) :
    copies 3 2 (p,q) (r,s) = (raw p q r s : ℂ) / 36 := by
  change rho 3 (p.1,q.1) (r.1,s.1) *
    (rho 3 (p.2.1,q.2.1) (r.2.1,s.2.1) * trivialPair ((),()) ((),())) = _
  simp only [raw, edge, trivialPair, Matrix.one_apply_eq, mul_one, rho, wedge,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Int.cast_mul, Int.cast_sub,
    apply_ite (Int.cast : ℤ → ℂ), Int.cast_one, Int.cast_zero, Nat.cast_ofNat]
  ring

private theorem filtered_entry (j i : Fin 3) (l t u : Fin 2) :
    act A (B j) (copies 3 2) (x j i t, y j i l t) (x j i u, y j i l u) =
      b j (y j i l t) * copies 3 2 (x j i t, y j i l t) (x j i u, y j i l u) *
        b j (y j i l u) := by
  have hb (z : H) : star (b j z) = b j z := by
    unfold b
    split_ifs <;> simp
  simp only [act, A, B, Matrix.kronecker, Matrix.diagonal_kronecker_diagonal,
    Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    distinct j i t, distinct j i u, ↓reduceIte, one_mul, Pi.star_apply, hb]

theorem term (j i : Fin 3) (l t u : Fin 2) :
    a i t * act A (B j) (copies 3 2) (x j i t, y j i l t) (x j i u, y j i l u) *
      star (a i u) = if i = 0 ∧ l = 1 then 0 else b j (y j i l t) * b j (y j i l u) / 36 := by
  have ha (v : Fin 2) : a i v = (sign i v : ℂ) := by
    unfold a sign
    split <;> simp
  rw [filtered_entry, copies_entry, ha, ha, star_intCast]
  calc
    _ = b j (y j i l t) * b j (y j i l u) / 36 *
        ((sign i t * raw (x j i t) (y j i l t) (x j i u) (y j i l u) * sign i u : ℤ) : ℂ) := by
      simp only [Int.cast_mul]
      ring
    _ = _ := by rw [oriented]; split <;> simp

end E17.Two
