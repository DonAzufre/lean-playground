module

public import LeanPlayground.A36.Rows.Basic
public import LeanPlayground.A36.Flags.Dimension
public import LeanPlayground.A36.Flags.Extremes
import Mathlib.Tactic.Ring

/-!
# Spatial row sizes and frequency excess

A spatial row inherits sparsity along every cyclic progression. On the
frequency side, splitting the slices of length `d*p` into shorter lines
of length `p` can only increase their total excess above the corresponding
threshold. This allows the dimension bound to be applied even when the
order is divisible by a higher power of `p`.
-/

@[expose] public noncomputable section

namespace A36.Rows

open Finset Flags ThreePrime

variable {p : ℕ} [NeZero p]

/-- The excess of each line of length `p` is counted at every point of
that line, giving a quantity independent of the choice of coordinates. -/
private def pointExcess (p : ℕ) [NeZero p] {n : ℕ} [NeZero n] (T : Finset (ZMod n)) : ℕ :=
  ∑ x : ZMod n, (#{k : ZMod p | x + ↑(n/p) * (k.val : ZMod n) ∈ T} - (p+1)/2)

omit [NeZero p] in
private theorem translate_grid {q d : ℕ} [NeZero q] [NeZero (d*p)]
    (hc : q.Coprime (d*p)) (l : ZMod q) (j : ZMod (d*p)) (k : ZMod p) :
    grid hc (l,j) + ↑(q*(d*p)/p) * (k.val : ZMod (q*(d*p))) =
      grid hc (l,j + (d : ZMod (d*p)) * k.val) := by
  have hp : 0 < p := Nat.pos_of_mul_pos_left (NeZero.pos (d*p))
  rw [show q*(d*p)/p = q*d by rw [← Nat.mul_assoc, Nat.mul_div_cancel _ hp]]
  rw [grid_apply, grid_apply]
  simp only [Nat.cast_add, Nat.cast_mul]
  rw [show j + (d : ZMod (d*p)) * k.val = ↑(j.val + d*k.val : ℕ) by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]]
  rw [ZMod.val_natCast, ← Nat.cast_mul q (_ % _), ← Nat.mul_mod_mul_left,
      ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_mul]
  ring

private theorem slice_le_point {q d : ℕ} [NeZero q] [NeZero (d*p)]
    (hp : Odd p) (hc : q.Coprime (d*p)) (T : Finset (ZMod (q*(d*p)))) :
    p * (∑ l, (slice hc T l - d*(p+1)/2)) ≤ pointExcess p T := by
  let P (l : ZMod q) (j : ZMod (d*p)) (k : ZMod p) :=
    grid hc (l,j) + ↑(q*(d*p)/p) * (k.val : ZMod (q*(d*p))) ∈ T
  have hcard (l : ZMod q) (k : ZMod p) : #{j | P l j k} = slice hc T l := by
    rw [slice, card_filter, card_filter]
    refine Fintype.sum_equiv (Equiv.addRight ((d : ZMod (d*p)) * k.val)) _ _ fun j => ?_
    simp only [P, translate_grid hc, Equiv.coe_addRight]
    rfl
  have hbound (l : ZMod q) : p * (slice hc T l - d*(p+1)/2) ≤
      ∑ j, (#{k | P l j k} - (p+1)/2) := by
    have hcount : ∑ j, #{k | P l j k} = p * slice hc T l := by
      simp only [card_filter]
      rw [sum_comm]
      have he (k) : (∑ j, if P l j k then 1 else 0) = slice hc T l :=
        (card_filter _ _).symm.trans (hcard l k)
      simp only [he, sum_const, card_univ, ZMod.card, smul_eq_mul]
    have hd : 2 ∣ p+1 := by obtain ⟨a,ha⟩ := hp; exact ⟨a+1, by omega⟩
    have h := sum_le_sum (s := univ) fun j _ =>
      (show #{k | P l j k} ≤ (#{k | P l j k} - (p+1)/2) + (p+1)/2 by omega)
    rw [hcount, sum_add_distrib, sum_const, card_univ, ZMod.card, smul_eq_mul] at h
    rw [Nat.mul_div_assoc _ hd, Nat.mul_sub, ← Nat.mul_assoc, Nat.mul_comm p d,
      Nat.sub_le_iff_le_add]
    exact h
  rw [mul_sum, pointExcess]
  refine (sum_le_sum (fun l _ => hbound l)).trans_eq ?_
  rw [← Fintype.sum_prod_type' (f := fun l j => #{k | P l j k} - (p+1)/2)]
  exact Fintype.sum_equiv (grid hc) _ _ fun _ => rfl

private theorem point_lower {n : ℕ} [NeZero n] (hp : Nat.Prime p) (ho : Odd n) (hd : p ∣ n)
    {S T : Finset (ZMod n)} {a : ℕ} (h : Band S T a) :
    p * (2*a) ≤ pointExcess p T + p := by
  obtain ⟨k,q,hq,hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne n) p hp.ne_one
  cases k with
  | zero => exact (hq (by simpa [hn] using hd)).elim
  | succ k =>
    rw [pow_succ, mul_comm] at hn
    subst n
    have : NeZero q := ⟨left_ne_zero_of_mul (NeZero.ne (q*(p^k*p)))⟩
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hc := ((hp.coprime_iff_not_dvd.mpr hq).symm).pow_right (k+1)
    rw [pow_succ] at hc
    have hp' := ho.of_dvd_nat hd
    obtain ⟨f,hf,he,hs,ht⟩ := h.space
    have hh := dimension (Nat.odd_mul.mp ho).1 hp' ⟨k,rfl⟩ hc S T h.even
      (h.sparse p (q*p^k) hp.one_lt (Nat.mul_assoc _ _ _)) f hf he hs ht
    rw [Fintype.card_fin] at hh
    refine (Nat.mul_le_mul_left p hh).trans ?_
    rw [mul_add]
    exact Nat.add_le_add (slice_le_point hp' hc T) (by split <;> simp)

variable {m : ℕ} [NeZero m]

omit [NeZero p] in
private theorem pos_progression (i : ZMod p) (x : ZMod m) (d j : ℕ) :
    pos i (x + (d : ZMod m) * (j : ZMod m)) =
      pos i x + (↑(d*p) : ZMod (m*p)) * (j : ZMod (m*p)) := by
  rw [show x + (d : ZMod m) * ↑j = ↑(x.val + d*j : ℕ) by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]]
  rw [pos, pos, ZMod.val_natCast, ← Nat.cast_mul p (_ % _), ← Nat.mul_mod_mul_left,
    Nat.mul_comm p m, ZMod.natCast_mod]
  push_cast
  ring

omit [NeZero p] in
/-- Each spatial row inherits the sparsity condition for every nontrivial
subgroup of the shorter cycle. -/
theorem row_sparse {S : Finset (ZMod (m*p))}
    (hS : ∀ (r d : ℕ) [NeZero r], 1 < r → d * r = m*p → ∀ x : ZMod (m*p),
      2 * #{j : ZMod r | x + (d : ZMod (m*p)) * (j.val : ZMod (m*p)) ∈ S} ≤ r)
    (i : ZMod p) :
    ∀ (r d : ℕ) [NeZero r], 1 < r → d * r = m → ∀ x : ZMod m,
      2 * #{j : ZMod r | x + (d : ZMod m) * (j.val : ZMod m) ∈ row S i} ≤ r := by
  intro r d _ hr hd x
  have h := hS r (d*p) hr (by rw [Nat.mul_right_comm, hd]) (pos i x)
  simpa only [row, mem_filter, mem_univ, true_and, pos_progression] using h

/-- Reflection exchanges opposite spatial rows. -/
theorem row_neg_card {S : Finset (ZMod (m*p))} (he : ∀ j, -j ∈ S ↔ j ∈ S) (i : ZMod p) :
    (row S (-i)).card = (row S i).card := by
  by_cases hi : i = 0
  · simp [hi]
  symm
  rw [row, row, card_filter, card_filter]
  let e : ZMod m ≃ ZMod m := (Equiv.neg _).trans (Equiv.subRight 1)
  refine Fintype.sum_equiv e _ _ fun j => ?_
  change (if pos i j ∈ S then 1 else 0) = if pos (-i) (-j-1) ∈ S then 1 else 0
  have h := neg_pos i j
  rw [ite_eq_right hi] at h
  simp only [← h, he]

/-- Spatial rows partition the support. -/
theorem row_card (S : Finset (ZMod (m*p))) :
    ∑ i, (row S i).card = S.card := by
  have h := Fintype.sum_equiv (posEquiv (m := m) (p := p))
    (fun z => if pos z.1 z.2 ∈ S then 1 else 0 : ZMod p × ZMod m → ℕ)
    (fun y => if y ∈ S then 1 else 0 : ZMod (m*p) → ℕ) (fun _ => rfl)
  rw [Fintype.sum_prod_type, ← card_filter, filter_mem_eq_inter, univ_inter] at h
  simp only [row, card_filter]
  exact h

/-- Raising the occupation threshold can only decrease the tile count. -/
theorem tiles_antitone (T : Finset (ZMod (m*p))) :
    Antitone (fun r => (tiles T r).card) := by
  intro i j hij
  exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, hij.trans (mem_filter.mp hx).2⟩

/-- The tail of the nested tile counts gives the excess above any
prescribed threshold. -/
theorem tiles_tail (T : Finset (ZMod (m*p))) (r : ℕ) :
    ∑ i ∈ Ico r p, (tiles T (i+1)).card = ∑ j, (tile T j - r) := by
  simp only [tiles, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← card_filter]
  have ht : tile T j ≤ p := (card_le_univ _).trans_eq (ZMod.card p)
  have hf : (Ico r p).filter (fun i => i+1 ≤ tile T j) = Ico r (tile T j) := by
    ext i
    simp only [mem_filter, mem_Ico]
    omega
  rw [hf, Nat.card_Ico]

/-- The first occupied slots, second occupied slots, and so on count
the whole frequency set. -/
theorem tiles_card (T : Finset (ZMod (m*p))) :
    ∑ i ∈ range p, (tiles T (i+1)).card = T.card := by
  have h := Fintype.sum_equiv (freqEquiv (m := m) (p := p))
    (fun z => if freq z.1 z.2 ∈ T then 1 else 0 : ZMod m × ZMod p → ℕ)
    (fun y => if y ∈ T then 1 else 0 : ZMod (m*p) → ℕ) (fun _ => rfl)
  rw [Fintype.sum_prod_type, ← card_filter, filter_mem_eq_inter, univ_inter] at h
  rw [range_eq_Ico, tiles_tail]
  simp only [tile, card_filter, Nat.sub_zero]
  exact h

omit [NeZero m] in
private theorem freq_translate (j : ZMod m) (k r : ZMod p) :
    freq j k + ↑(m*p/p) * (r.val : ZMod (m*p)) = freq j (k+r) := by
  rw [freq, freq, Nat.mul_div_cancel m (NeZero.pos p), ZMod.val_add,
    ← Nat.cast_mul m (_ % _), ← Nat.mul_mod_mul_left, ZMod.natCast_mod,
    Nat.cast_mul, Nat.cast_add, mul_add, add_assoc]

private theorem point_eq (T : Finset (ZMod (m*p))) :
    pointExcess p T = p * (∑ j, (tile T j - (p+1)/2)) := by
  let F (x : ZMod (m*p)) := #{k : ZMod p | x + ↑(m*p/p) * (k.val : ZMod (m*p)) ∈ T}
  have hf (j : ZMod m) (k : ZMod p) : F (freq j k) = tile T j := by
    unfold F tile
    rw [card_filter, card_filter]
    refine Fintype.sum_equiv (Equiv.addLeft k) _ _ fun r => ?_
    rw [Equiv.coe_addLeft, freq_translate]
  have h := Fintype.sum_equiv (freqEquiv (m := m) (p := p))
    (fun z => F (freq z.1 z.2) - (p+1)/2) (fun y => F y - (p+1)/2) (fun _ => rfl)
  rw [Fintype.sum_prod_type] at h
  refine h.symm.trans ?_
  simp only [hf, sum_const, card_univ, ZMod.card, smul_eq_mul, ← mul_sum]

/-- A band of dimension `a` needs at least `2*a-1` occupied frequency
slots beyond the first `(p+1)/2` slots in each tile. -/
theorem excess_lower (hp : p.Prime) (ho : Odd (m*p))
    {S T : Finset (ZMod (m*p))} {a : ℕ} (h : Band S T a) :
    2*a ≤ (∑ j, (tile T j - (p+1)/2)) + 1 := by
  have hl := point_lower hp ho (dvd_mul_left p m) h
  rw [point_eq] at hl
  apply Nat.le_of_mul_le_mul_left _ hp.pos
  rwa [mul_add, mul_one]

end A36.Rows
