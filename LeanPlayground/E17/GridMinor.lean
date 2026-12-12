module

public import LeanPlayground.E17.GridBase

/-!
# Strict principal minors under local refinements

If sibling off-diagonal weights have the same ratio, their cross term
is bounded by the arithmetic mean of the two diagonal cross terms.
Equality forces the diagonal pairs to be proportional as well.
-/
@[expose] public noncomputable section
namespace E17.Grid

def Margin (q : W) (i j k : Fin 3) : Prop :=
  q (i,j)*q (j,i) ≤ q (i,i)*q (j,j) ∧
  (q (i,i) ≠ 0 → q (j,j) ≠ 0 → q (k,k) ≠ 0 → q (i,j)*q (j,i) < q (i,i)*q (j,j))

private theorem cross {x y z : ℝ} (h : x^2 ≤ y*z) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    2*x ≤ y+z ∧ (2*x = y+z → y = z) := by
  constructor
  · by_contra! hn
    have hv := mul_pos (sub_pos.mpr hn) (show 0 < 2*x+(y+z) by linarith)
    nlinarith only [hv,h,sq_nonneg (y-z)]
  · intro he
    have hh := congrArg (fun a : ℝ => a^2) he
    have ht : (y-z)^2 ≤ 0 := by nlinarith only [hh,h]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm ht (sq_nonneg _)))

private theorem both {a b c d : ℝ} (he : a*d = c*b) (hi : a+c ≠ 0) (hj : b+d ≠ 0)
    (h : a ≠ 0 ∨ b ≠ 0) : a ≠ 0 ∧ b ≠ 0 := by
  constructor
  · intro ha
    rw [ha,zero_mul] at he
    exact h.elim (fun hn => hn ha) fun hb =>
      (mul_ne_zero (show c ≠ 0 by simpa only [ha,zero_add] using hi) hb) he.symm
  · intro hb
    rw [hb,mul_zero] at he
    exact h.elim (fun ha =>
      (mul_ne_zero ha (show d ≠ 0 by simpa only [hb,zero_add] using hj)) he) (fun hn => hn hb)

theorem Margin.add {q r : W} {i j k : Fin 3} (h : Margin q i j k) (g : Margin r i j k)
    (hq : 0 ≤ q) (hr : 0 ≤ r)
    (he : q (i,j)*r (j,i) = r (i,j)*q (j,i))
    (f : q (k,k) ≠ 0 → q (i,i) ≠ 0 ∨ q (j,j) ≠ 0)
    (f' : r (k,k) ≠ 0 → r (i,i) ≠ 0 ∨ r (j,j) ≠ 0) : Margin (q+r) i j k := by
  have hc : (q (i,j)*r (j,i))^2 ≤ (q (i,i)*r (j,j))*(r (i,i)*q (j,j)) := by
    rw [sq]
    calc
      _ = (q (i,j)*q (j,i))*(r (i,j)*r (j,i)) := by
        conv => lhs; rhs; rw [he]
        ring
      _ ≤ (q (i,i)*q (j,j))*(r (i,i)*r (j,j)) :=
        mul_le_mul h.1 g.1 (mul_nonneg (hr _) (hr _)) (mul_nonneg (hq _) (hq _))
      _ = _ := by ring
  obtain ⟨h₁,h₂⟩ := cross hc (mul_nonneg (hq _) (hr _)) (mul_nonneg (hr _) (hq _))
  simp only [Margin,Pi.add_apply]
  constructor
  · linarith only [h.1,g.1,he,h₁]
  intro hi hj hk
  by_contra! hn
  have hd := h₂ (by linarith only [h.1,g.1,hn,he,h₁])
  by_cases hqk : q (k,k) = 0
  · have hrk : r (k,k) ≠ 0 := by simpa only [hqk,zero_add] using hk
    obtain ⟨hri,hrj⟩ := both hd.symm (by rwa [add_comm]) (by rwa [add_comm]) (f' hrk)
    linarith only [h.1,g.2 hri hrj hrk,hn,he,h₁]
  · obtain ⟨hqi,hqj⟩ := both hd hi hj (f hqk)
    linarith only [h.2 hqi hqj hqk,g.1,hn,he,h₁]

end E17.Grid
