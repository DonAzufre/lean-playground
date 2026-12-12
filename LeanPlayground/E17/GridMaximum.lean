module

public import LeanPlayground.E17.GridCycle
public import LeanPlayground.E17.GridRoot

/-!
# The missing permutation is uniquely determined by the other party

For a six-word outcome and a full opposite support, the missing
permutation uniquely maximizes the product of the opposite weights.
Transpositions are controlled by the strict principal minors. The two
three-cycles have equal products, so the three minor bounds also rule
them out. The root of a local protocol admits no such refinement.
-/

@[expose] public noncomputable section
namespace E17.Grid
variable {p q : W}

def product (q : W) (e : Equiv.Perm (Fin 3)) : ℝ :=
  q (0,e 0) * q (1,e 1) * q (2,e 2)

private theorem best (h : Plan p q) (hp : Six p) (hq : mask q = 511)
    (i j k : Fin 3) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (hd : ¬(i = 0 ∧ j = 1 ∧ k = 2)) :
    q (0,i)*q (1,j)*q (2,k) < q (0,0)*q (1,1)*q (2,2) := by
  have hn := (all_entries q).mp hq
  have pos (x : G) : 0 < q x := lt_of_le_of_ne (h.nonneg.2 x) (hn x).symm
  have hm {i j k : Fin 3} (u : i ≠ j) (v : i ≠ k) (w : j ≠ k) :=
    (h.margin hp u v w).2 (hn _) (hn _) (hn _)
  have e₁ := hm (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  have e₂ := hm (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
  have e₃ := hm (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
  have hc : q (0,1)*q (1,2)*q (2,0) = q (1,0)*q (2,1)*q (0,2) := h.cycle hp hq
  have hs : q (0,1)*q (1,2)*q (2,0) < q (0,0)*q (1,1)*q (2,2) := by
    have hu := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right e₁
      (mul_pos (pos (1,2)) (pos (2,1)))) (mul_pos (pos (2,0)) (pos (0,2)))
    have hv := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left e₂
      (mul_pos (pos (0,0)) (pos (1,1)))) (mul_pos (pos (2,0)) (pos (0,2)))
    have hw := mul_lt_mul_of_pos_left e₃
      (mul_pos (mul_pos (pos (0,0)) (pos (1,1))) (mul_pos (pos (1,1)) (pos (2,2))))
    by_contra! hle
    have hsq := mul_le_mul hle (hle.trans hc.le)
      (mul_pos (mul_pos (pos (0,0)) (pos (1,1))) (pos (2,2))).le
      (mul_pos (mul_pos (pos (0,1)) (pos (1,2))) (pos (2,0))).le
    linarith only [hsq,hu,hv,hw]
  have cases' : (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 0 ∧ k = 1) ∨
      (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by
    omega
  rcases cases' with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact hs
  · linarith only [hs,hc]
  · exact mul_lt_mul_of_pos_right e₁ (pos (2,2))
  · linarith only [mul_lt_mul_of_pos_left e₂ (pos (0,0))]
  · linarith only [mul_lt_mul_of_pos_left e₃ (pos (1,1))]

theorem Plan.strict_max (h : Plan p q) (hq : mask q = 511) {e : Equiv.Perm (Fin 3)}
    (hp : ∀ i j, p (i,e j) ≠ 0 ↔ i ≠ j) (f : Equiv.Perm (Fin 3)) (hf : f ≠ e) :
    product q f < product q e := by
  let t := f.trans e.symm
  have hh := h.reindex (Equiv.refl _) e
  have hq' : mask (fun z => q (z.1,e z.2)) = 511 :=
    (all_entries _).mpr fun _ => (all_entries q).mp hq _
  have he (i : Fin 3) : e (t i) = f i := e.apply_symm_apply _
  have hd : ¬ (t 0 = 0 ∧ t 1 = 1 ∧ t 2 = 2) := by
    rintro ⟨a,b,c⟩
    apply hf
    ext i
    have hi : t i = i := by
      have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hc with rfl|rfl|rfl <;> assumption
    rw [← he i, hi]
  have ht := best hh hp hq' (t 0) (t 1) (t 2)
    (t.injective.ne (by decide)) (t.injective.ne (by decide)) (t.injective.ne (by decide)) hd
  simpa only [product, Equiv.refl_apply, he] using ht

theorem unique_six (p r q : W) (h : Plan p q) (g : Plan r q) (hq : mask q = 511)
    (hp : ∃ e : Equiv.Perm (Fin 3), ∀ i j, p (i,e j) ≠ 0 ↔ i ≠ j)
    (hr : ∃ e : Equiv.Perm (Fin 3), ∀ i j, r (i,e j) ≠ 0 ↔ i ≠ j) : mask p = mask r := by
  obtain ⟨e,he⟩ := hp
  obtain ⟨f,hf⟩ := hr
  have hef : f = e := by
    by_contra hn
    exact (h.strict_max hq he f hn).not_ge (g.strict_max hq hf e (Ne.symm hn)).le
  subst f
  apply mask_ext (mask_lt r)
  rintro ⟨i,j⟩
  obtain ⟨k,rfl⟩ := e.surjective j
  rw [hit,hf,he]

theorem Plan.stable (h : Plan p q) : Stable p q := Grid.stable unique_six h

/-- The only nonempty support opposite all nine entries is the complement
of a permutation. Swapping the parties gives the other orientation. -/
theorem Plan.six_of_full (h : Plan p q) (hp : p ≠ 0) (hq : mask q = 511) :
    ∃ e : Equiv.Perm (Fin 3), ∀ i j, p (i,e j) ≠ 0 ↔ i ≠ j :=
  (six_or_zero_of_full unique_six h hq).resolve_left hp

/-- In coordinates matching the missing permutation, every two-by-two
principal minor of the full partner is strictly positive. -/
theorem Plan.full_minor (h : Plan p q) (hq : mask q = 511) {e : Equiv.Perm (Fin 3)}
    (hp : ∀ i j, p (i,e j) ≠ 0 ↔ i ≠ j) {i j : Fin 3} (hij : i ≠ j) :
    q (i,e j) * q (j,e i) < q (i,e i) * q (j,e j) := by
  obtain ⟨k,hik,hjk⟩ :=
    (show ∀ i j : Fin 3, ∃ k, i ≠ k ∧ j ≠ k by decide) i j
  have hn := (all_entries q).mp hq
  exact ((h.reindex (Equiv.refl _) e).margin hp hij hik hjk).2
    (hn _) (hn _) (hn _)

theorem impossible : ¬Plan (fun _ => 1) (fun _ => 1) :=
  no_root unique_six

end E17.Grid
