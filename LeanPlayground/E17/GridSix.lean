module

public import LeanPlayground.E17.GridMask
public import LeanPlayground.E17.GridTable

/-! # Supports paired with the six off-diagonal words -/

@[expose] public noncomputable section
namespace E17.Grid

def Six (p : W) : Prop := ∀ i j, p (i,j) ≠ 0 ↔ i ≠ j

def Wide (q : W) : Prop := ∀ i, q (i,i) ≠ 0

private theorem bit_six : ∀ i j : Fin 3, (238:ℕ).testBit (idx (i,j)) = true ↔ i ≠ j := by
  decide +kernel

theorem Six.mask_eq {p : W} (hp : Six p) : mask p = 238 :=
  mask_ext (by decide) fun x => (bit_six x.1 x.2).trans (hp x.1 x.2).symm

theorem six_iff (p : W) : Six p ↔ mask p = 238 := by
  refine ⟨Six.mask_eq, ?_⟩
  intro h i j
  rw [← hit, h, bit_six]

private theorem submask :
    ∀ b : Fin 512, ok 238 b.val → (∀ i : Fin 3, b.val.testBit (idx (i,i)) = true) →
      ∀ a : Fin 512, ok a.val b.val → a.val ||| 238 = 238 → a.val = 0 ∨ a.val = 238 := by
  decide +kernel

theorem Six.shrink {p q : W} (hp : Six p) (hq : Wide q) (h : ok (mask p) (mask q))
    {a b : ℕ} (ha : ok a (mask q)) (_hb : ok b (mask q)) (he : a ||| b = mask p) :
    a = mask p ∨ b = mask p := by
  have ht : a ||| mask p = mask p := by rw [← he, ← Nat.or_assoc, Nat.or_self]
  rw [hp.mask_eq] at h ht he ⊢
  rcases submask ⟨mask q,mask_lt q⟩ h (fun i => (hit _).mpr (hq i)) ⟨a,ha.1⟩ ha ht with hz|hz
  · change a = 0 at hz
    exact .inr (by simpa [hz] using he)
  · exact .inl hz

private theorem diag_bits : ∀ m : Fin 512, ok 238 m.val → ∀ i j k : Fin 3,
    i ≠ j → i ≠ k → j ≠ k → m.val.testBit (idx (k,k)) = true →
      m.val.testBit (idx (i,i)) = true ∨ m.val.testBit (idx (j,j)) = true := by
  decide +kernel

theorem Six.diag {p q : W} (hp : Six p) (h : ok (mask p) (mask q))
    {i j k : Fin 3} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
    q (k,k) ≠ 0 → q (i,i) ≠ 0 ∨ q (j,j) ≠ 0 := by
  rw [hp.mask_eq] at h
  rw [← hit, ← hit, ← hit]
  exact diag_bits ⟨mask q,mask_lt q⟩ h i j k a b c

private theorem zero_iff {q : W} (x : G) : q x = 0 ↔ (mask q).testBit (idx x) = false := by
  simp [← Bool.not_eq_true, hit]

private theorem miss_bits : ∀ m : Fin 512, ok 238 m.val → ∀ i j k : Fin 3,
    i ≠ j → i ≠ k → j ≠ k → m.val.testBit (idx (k,k)) = false →
      m.val.testBit (idx (i,k)) = false ∧ m.val.testBit (idx (k,i)) = false ∧
      m.val.testBit (idx (j,k)) = false ∧ m.val.testBit (idx (k,j)) = false := by
  decide +kernel

theorem Six.miss {p q : W} (hp : Six p) (h : ok (mask p) (mask q))
    {i j k : Fin 3} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) (hk : q (k,k) = 0) :
    q (i,k) = 0 ∧ q (k,i) = 0 ∧ q (j,k) = 0 ∧ q (k,j) = 0 := by
  rw [hp.mask_eq] at h
  simp only [zero_iff] at hk ⊢
  exact miss_bits ⟨mask q,mask_lt q⟩ h i j k a b c hk

private theorem small_bits : ∀ m : Fin 512, ok 238 m.val → m.val ≠ 0 → m.val ≠ 511 →
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      m.val.testBit (idx (i,j)) = true ∧ m.val.testBit (idx (j,i)) = true ∧
      m.val.testBit (idx (j,k)) = false ∧ m.val.testBit (idx (k,j)) = false ∧
      m.val.testBit (idx (j,j)) = true := by
  decide +kernel

theorem Six.small {p q : W} (hp : Six p) (h : ok (mask p) (mask q))
    (hn : mask q ≠ 0) (hf : mask q ≠ 511) :
    ∃ i j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ q (i,j) ≠ 0 ∧ q (j,i) ≠ 0 ∧
      q (j,k) = 0 ∧ q (k,j) = 0 ∧ q (j,j) ≠ 0 := by
  rw [hp.mask_eq] at h
  obtain ⟨i,j,k,ha,hb,hc,hij,hji,hjk,hkj,hjj⟩ :=
    small_bits ⟨mask q,mask_lt q⟩ h hn hf
  exact ⟨i,j,k,ha,hb,hc,(hit _).mp hij,(hit _).mp hji,(zero_iff _).mpr hjk,
    (zero_iff _).mpr hkj,(hit _).mp hjj⟩

end E17.Grid
