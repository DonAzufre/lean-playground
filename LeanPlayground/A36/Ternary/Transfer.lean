module

public import LeanPlayground.A36.ThreePrime.Transfer
public import LeanPlayground.A36.Ternary.Block

/-!
# An arbitrary number of rows at a power of three

Each residue class modulo `d` contributes at most one coordinate per
row. Reduce a nonempty array in characteristic three, then restrict to
one nonempty block of three columns. The multiplicity estimates
descend to this block with their exponents divided by `d`.
-/

@[expose] public section

namespace A36.Ternary

open Finset IsLocalRing Polynomial PrimePower ThreePrime
open scoped Classical

variable {K : Type} [Field K] {d : ℕ} [NeZero (d * 3)]

private theorem split_index (j : ZMod (d * 3)) :
    ∃ i : ZMod 3, (↑(j.val % d + d * i.val : ℕ) : ZMod (d * 3)) = j := by
  have hd : 0 < d := Nat.pos_of_mul_pos_right (NeZero.pos (d * 3))
  have hlt : j.val / d < 3 := (Nat.div_lt_iff_lt_mul hd).mpr
    (by rw [Nat.mul_comm 3 d]; exact j.val_lt)
  exact ⟨↑(j.val / d), by rw [ZMod.val_natCast_of_lt hlt, Nat.mod_add_div, ZMod.natCast_zmod_val]⟩

/-- Distinct support points in the same row have distinct residues modulo `d`. -/
private theorem row_weight (F : ZMod (d * 3) → K)
    (hrow : ∀ s < d, weight (fun i : ZMod 3 => F ↑(s + d * i.val)) ≤ 1) :
    weight F ≤ d := by
  classical
  have hd : 0 < d := Nat.pos_of_mul_pos_right (NeZero.pos (d * 3))
  refine le_trans ?_ (card_range d).le
  refine card_le_card_of_injOn (fun j => j.val % d)
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ hd)) ?_
  intro j hj k hk (h : j.val % d = k.val % d)
  obtain ⟨i, hi⟩ := split_index j
  obtain ⟨l, hl⟩ := split_index k
  rw [h] at hi
  have hil := card_le_one.mp (hrow _ (Nat.mod_lt k.val hd)) i
    (mem_filter.mpr ⟨mem_univ _, by simpa only [hi] using (mem_filter.mp hj).2⟩) l
    (mem_filter.mpr ⟨mem_univ _, by simpa only [hl] using (mem_filter.mp hk).2⟩)
  rw [hil] at hi
  exact hi.symm.trans hl

/-- Select one nonempty block after reduction. Each label class in its
zeroth moment still has size bounded by the corresponding column of
the original characteristic-zero grid. -/
theorem reduction [CharZero K] {q : ℕ} [NeZero q]
    (hn : ¬ 3 ∣ q) (hd : ∃ k : ℕ, d = 3 ^ k)
    (w u : K) (hw : IsPrimitiveRoot w q) (hu : IsPrimitiveRoot u (d * 3))
    (F : ZMod q → ZMod (d * 3) → K) (hpos : ∃ r j, F r j ≠ 0)
    (hrow : ∀ r, ∀ s < d, weight (fun i : ZMod 3 => F r ↑(s + d * i.val)) ≤ 1)
    (T : ZMod q → ℕ) (hsize : ∑ l, T l = weight (Function.uncurry F))
    (hfreq : ∀ l : ZMod q, weight (fun i : ZMod (d * 3) => ∑ j : ZMod (d * 3),
      (∑ r : ZMod q, F r j * w ^ (l.val * r.val)) * u ^ (i.val * j.val)) = T l) :
    (∑ l, T l ≤ q * d) ∧ ∃ s < d, ∃ (L : Type) (_ : Field L) (_ : CharP L 3)
      (v : L) (x : ZMod q → L) (σ : ZMod q → ZMod 3),
      IsPrimitiveRoot v q ∧ (∃ r, x r ≠ 0) ∧
      (∀ j, #{r : ZMod q | x r ≠ 0 ∧ σ r = j} ≤ weight (fun r => F r ↑(s + d * j.val))) ∧
      (∀ l, T l ≤ 2 * d → ∑ r, x r * v ^ (l.val * r.val) = 0) ∧
      (∀ l, T l ≤ d → ∑ r, (x r * (↑(σ r).val : L)) * v ^ (l.val * r.val) = 0) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hsum : ∑ l, T l ≤ q * d := by
    rw [hsize]
    calc
      _ = ∑ r, weight (F r) := by
        simp only [weight, card_filter, Fintype.sum_prod_type, Function.uncurry_apply_pair]
        rfl
      _ ≤ ∑ _ : ZMod q, d := sum_le_sum fun r _ => row_weight (F r) (hrow r)
      _ = _ := by rw [sum_const, card_univ, ZMod.card, smul_eq_mul]
  obtain ⟨V, c, f, hchar, hc, hf, ⟨r, j, hrj⟩, hsupp⟩ := rescale_grid 3 F hpos
  let W : V := ⟨w, root_mem V (NeZero.pos q) hw.pow_eq_one⟩
  have hW : IsPrimitiveRoot (residue V W) q :=
    primitive_reduce (p := 3) V hn W hw
  have hdpos : 0 < d := Nat.pos_of_mul_pos_right (NeZero.pos (d * 3))
  let s := j.val % d
  have hs : s < d := Nat.mod_lt _ hdpos
  let B := fun a (i : ZMod 3) => residue V (f a ↑(s + d * i.val))
  have hb : ∃ a i, B a i ≠ 0 := by
    obtain ⟨i, hi⟩ := split_index j
    exact ⟨r, i, by simpa only [B, s, hi] using hrj⟩
  have hr (a) : weight (B a) ≤ 1 :=
    (weight_le_of_support (fun i : ZMod 3 => hsupp a ↑(s + d * i.val))).trans (hrow a s hs)
  have hm (l : ZMod q) : (X - 1) ^ ((d * 3 - T l) / d) ∣
      poly (fun j => ∑ r : ZMod q, B r j * residue V W ^ (l.val * r.val)) := by
    have h := transfer_mode hd V W u hu F f c hc hf l _ (hfreq l)
    exact block_dvd hd _ h s hs
  obtain ⟨x, σ, hx, hsσ, h0, h1⟩ := block_moments hdpos (residue V W) T B hb hr hm
  refine ⟨hsum, s, hs, ResidueField V, inferInstance, hchar, residue V W, x, σ,
    hW, hx, ?_, h0, h1⟩
  exact fun i => (hsσ i).trans (weight_le_of_support (fun a => hsupp a ↑(s + d * i.val)))

/-- If the two moments are impossible, no sparse nonempty grid with these
row and column bounds can preserve its Fourier weight. -/
theorem transfer [CharZero K] {q : ℕ} [NeZero q] (hcore : Obstruction q d)
    (hn : ¬ 3 ∣ q) (hd : ∃ k : ℕ, d = 3 ^ k)
    (w u : K) (hw : IsPrimitiveRoot w q) (hu : IsPrimitiveRoot u (d * 3))
    (F : ZMod q → ZMod (d * 3) → K) (hpos : ∃ r j, F r j ≠ 0)
    (hrow : ∀ r, ∀ s < d, weight (fun i : ZMod 3 => F r ↑(s + d * i.val)) ≤ 1)
    (hcol : ∀ j, weight (fun r => F r j) ≤ q / 2)
    (T : ZMod q → ℕ) (hsize : ∑ l, T l = weight (Function.uncurry F))
    (hfreq : ∀ l : ZMod q, weight (fun i : ZMod (d * 3) => ∑ j : ZMod (d * 3),
      (∑ r : ZMod q, F r j * w ^ (l.val * r.val)) * u ^ (i.val * j.val)) = T l) :
    False := by
  obtain ⟨hsum, _, _, L, _, _, v, x, σ, hv, hx, hσ, h0, h1⟩ :=
    reduction hn hd w u hw hu F hpos hrow T hsize hfreq
  exact hcore hv T hsum x σ hx (fun j => (hσ j).trans (hcol _)) h0 h1

end A36.Ternary
