module

public import LeanPlayground.A36.Rows.Noncentral
public import LeanPlayground.A36.Flags.Density
import Mathlib.Tactic.Linarith

/-!
# Two bounds for the same simultaneous support space

One may observe the row of multiples of the prime first or last.
The other observations then involve alternately the even-indexed
and the odd-indexed counts of frequency tiles.
-/

@[expose] public noncomputable section

namespace A36.Rows

open Finset

variable {m p : ℕ} [NeZero m] [NeZero p] [NeZero (m*p)]
  {S T : Finset (ZMod (m*p))} {a r : ℕ}

omit [NeZero m] [NeZero p] in
private theorem family (H : Flags.Band S T a) :
    ∃ f : Fin a → Vec (m*p), LinearIndependent ℂ f ∧ ∀ i, joint S T (f i) := by
  obtain ⟨f,hf,he,hs,ht⟩ := H.space
  exact ⟨f,hf,fun i => ⟨he i,hs i,ht i⟩⟩

theorem first_bound (hr : p = 2*r+1) (hp : p.Prime) (ho : Odd (m*p))
    (H : Flags.Band S T a) :
    (2:ℝ)*r*a ≤ 2*r*central m (row S 0).card (tiles T 1).card +
      ((S.card:ℝ)-(row S 0).card) *
        (∑ j ∈ range r, ratio m (tiles T (2*j+2)).card) := by
  obtain ⟨hm,hop⟩ := Nat.odd_mul.mp ho
  obtain ⟨f,hf,h⟩ := family H
  obtain ⟨b,c,hbc,g,v,hg,hv,h0,hg',hv'⟩ := Flags.rank_split f hf (observe 0) away (joint S T)
    (joint_sum h) (fun _ h h0 hz => joint_ext hop h hz h0)
  have hc := noncentral hr (C := {0}) (by simp) hp hm hop H v hv hv' (by simpa using h0)
  rw [card_singleton] at hc
  have hb := observe_zero hp hm g hg hg' ∅ (by simp)
  rw [card_empty, zero_add] at hb
  rw [Fintype.card_fin] at hbc
  rw [← hbc, Nat.cast_add, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) hc

theorem last_bound (hr : p = 2*r+1) (hp : p.Prime) (ho : Odd (m*p))
    (H : Flags.Band S T a) :
    (2:ℝ)*r*a ≤ 2*r*central m (row S 0).card (tiles T p).card +
      ((S.card:ℝ)-(row S 0).card) *
        (∑ j ∈ range r, ratio m (tiles T (2*j+1)).card) := by
  obtain ⟨hm,hop⟩ := Nat.odd_mul.mp ho
  obtain ⟨f,hf,h⟩ := family H
  obtain ⟨b,c,hbc,g,v,hg,hv,h0,hg',hv'⟩ := Flags.rank_split f hf away (observe 0) (joint S T)
    (joint_sum h) (fun _ h => joint_ext hop h)
  have hb := noncentral hr (C := ∅) (by simp) hp hm hop H g hg hg' (by simp)
  simp only [card_empty, add_zero] at hb
  have hc := observe_zero hp hm v hv hv' (univ.erase 0) (fun i j hj =>
    away_zero hop (hv i) (h0 i) j (mem_erase.mp hj).1)
  rw [card_erase_of_mem (mem_univ 0), card_univ, ZMod.card, Nat.sub_add_cancel hp.pos] at hc
  rw [Fintype.card_fin] at hbc
  rw [← hbc, add_comm b, Nat.cast_add, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left hc (by positivity)) hb

/-- Numerical conditions independent of the geometry of the original
supports. `u j` counts frequency tiles with at least `j` members. -/
structure Data (p m a r s x : ℕ) (u : ℕ → ℕ) : Prop where
  half : 2*x ≤ m
  subset : x ≤ s
  total : s ≤ r*m
  mono : Antitone u
  start : u 1 ≤ m
  sum : ∑ i ∈ range p, u (i+1) = s
  tail : 2*a ≤ (∑ i ∈ Ico (r+1) p, u (i+1)) + 1
  first : (2:ℝ)*r*a ≤ 2*r*central m x (u 1) +
      ((s:ℝ)-x) * (∑ j ∈ range r, ratio m (u (2*j+2)))
  last : (2:ℝ)*r*a ≤ 2*r*central m x (u p) +
      ((s:ℝ)-x) * (∑ j ∈ range r, ratio m (u (2*j+1)))

/-- Produce all the numerical conditions from a band. -/
theorem row_data (hr : p = 2*r+1) (hp : p.Prime) (ho : Odd (m*p)) (hm : 1 < m)
    (H : Flags.Band S T a) :
    Data p m a r S.card (row S 0).card (fun j => (tiles T j).card) := by
  obtain ⟨hmo,hop⟩ := Nat.odd_mul.mp ho
  refine ⟨?_,?_,?_,tiles_antitone T,(card_le_univ _).trans_eq (ZMod.card _),
    (tiles_card T).trans H.size.symm,?_,first_bound hr hp ho H,last_bound hr hp ho H⟩
  · have h0 := Flags.density hmo (row S 0) _ (row_sparse H.sparse 0 m 1 hm (one_mul m))
    apply Nat.le_of_mul_le_mul_right _ (NeZero.pos m)
    nlinarith [Nat.sub_add_cancel hm.le]
  · rw [← row_card]
    exact single_le_sum (f := fun i => (row S i).card) (fun _ _ => Nat.zero_le _) (mem_univ 0)
  · have h := Flags.density hop S _ (H.sparse p m hp.one_lt rfl)
    rw [show p-1=2*r by omega] at h
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*p by have := hp.pos; omega)
    convert h using 1
    ring
  · rw [show r+1 = (p+1)/2 by omega, tiles_tail]
    exact excess_lower hp ho H

end A36.Rows
