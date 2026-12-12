module

public import LeanPlayground.E17.Leaf
public import LeanPlayground.E17.FormBounds
public import LeanPlayground.E17.Projector
public import LeanPlayground.E17.Compression
public import LeanPlayground.E17.Results

/-!
# An asymptotic converse from a moment estimate

For n pairs let r = d^n be the local input dimension, m = 2^k the
output dimension. We charge each terminal branch against two positive measures, its
input probability and its weight on the identity. The sums are 1 and r².
If m grows too quickly the two charges together cannot pay for even half
of the desired Bell overlap. All constants in this argument are independent
of the protocol tree.
-/

@[expose] public noncomputable section
namespace E17
open Matrix Filter
open scoped ComplexOrder

/-- Uniform compression estimate at moment p for every local output size. -/
def CutEstimateAt (d p : ℕ) (c : ℝ) (n : ℕ) : Prop :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (A : Matrix J (word d n) ℂ), ∃ Q : Matrix J J ℂ,
      hs2 (1-Q) ≤ (Fintype.card J : ℝ)/16 ∧
      ∀ B : Matrix J (word d n) ℂ,
      (Fintype.card J : ℝ) * c^n * ((d:ℝ)^n)^p * (form (copies d n) (cut A Q B))^p ≤
        16 * (hs2 A * hs2 B)^p

abbrev CutEstimate (p : ℕ) (c : ℝ) (n : ℕ) := CutEstimateAt 3 p c n

private theorem tiny_form {m a r u x : ℝ} {p : ℕ} (hp : 0 < p)
    (hm : 0 < m) (ha : 0 < a) (hr : 0 < r) (hu : 0 ≤ u)
    (hsize : (16:ℝ)^(p+1) * r^p ≤ m^(p+1) * a)
    (h : m * a * r^p * x^p ≤ 16 * u^p) :
    x ≤ m / (16*r^2) * u := by
  have hpos : 0 < m * a * r^p := by positivity
  by_contra! hlt
  have h' := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt (by positivity) hp.ne') hpos
  have h1 : 16 * u^p ≤ m * a * r^p * (m / (16 * r^2) * u)^p := by
    calc
      _ = ((16:ℝ)^(p+1) * r^p) * (u^p / (16^p * r^p)) := by
        rw [pow_succ]; field_simp
      _ ≤ (m^(p+1) * a) * (u^p / (16^p * r^p)) :=
        mul_le_mul_of_nonneg_right hsize (by positivity)
      _ = _ := by
        rw [pow_succ, mul_pow, div_pow, mul_pow, ← pow_mul, mul_comm 2 p, pow_mul]
        field_simp
  exact h'.not_ge (h.trans h1)

/-- A bound which can be summed against two traces, with no assumption
on the order of local measurements. -/
def TwoTraces {H : Type} [Fintype H] [DecidableEq H]
    (R : Bi H) (k : ℕ) (s : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    (∀ {O : Type} [Fintype O] [DecidableEq O] (A B : Matrix O H ℂ),
      Fintype.card O = 2 ^ k →
      overlap (act A B R) ≤ a * (act A B R).trace.re + b * (act A B 1).trace.re) →
    s ≤ a * R.trace.re + b * (1 : Bi H).trace.re

def budgetBlockAt (d n k : ℕ) (ε : ℝ) : Prop :=
  ∃ s, TwoTraces (copies d n) k s ∧ (2:ℝ)^k * (1 - ε) ≤ s

abbrev budgetBlock := budgetBlockAt 3

theorem block.budgetAt {d n k : ℕ} {ε : ℝ} (h : block d n k ε) (hd : 2 ≤ d) :
    budgetBlockAt d n k ε := by
  obtain ⟨s,hs,he⟩ := h
  exact ⟨s, fun _ _ ha hb hl => hs.two_traces (copies_state hd n).1 ha hb hl, he⟩

theorem block.budget {n k : ℕ} {ε : ℝ} (h : block 3 n k ε) : budgetBlock n k ε :=
  h.budgetAt (by decide)

/-- Any positive cutoff scale satisfying the moment threshold yields
a bound on the absolute score, independently of the requested output length. -/
theorem budget_at_size {d p n k : ℕ} (hd : 2 ≤ d) {c m s : ℝ} (hp : 0 < p)
    (hc : 0 < c) (hm : 0 < m)
    (hsize : (16:ℝ)^(p+1) * ((d:ℝ)^n)^p ≤ m^(p+1) * c^n)
    (hcut : ∀ {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
      (A : Matrix J (word d n) ℂ), Fintype.card J = 2^k →
      ∃ Q : Matrix J J ℂ, hs2 (1-Q) ≤ m/16 ∧ ∀ B : Matrix J (word d n) ℂ,
        m * c^n * ((d:ℝ)^n)^p * (form (copies d n) (cut A Q B))^p ≤ 16 * (hs2 A * hs2 B)^p)
    (hs : TwoTraces (copies d n) k s) : s ≤ m / 4 := by
  let r := (d:ℝ)^n
  have hd0 : 0 < d := by omega
  have hr : 0 < r := by unfold r; positivity
  have hρ := copies_state hd n
  have hb : s ≤ m/8 * (copies d n).trace.re + (m/(8*r^2)) * (1 : Bi (word d n)).trace.re := by
    apply hs _ _ (by positivity) (by positivity)
    intro O fin dec A B size
    have : Nonempty O := Fintype.card_pos_iff.mp (by rw [size]; positivity)
    obtain ⟨Q, hQ, hB⟩ := hcut A size
    have h1 := hB B
    have hx := tiny_form hp hm (pow_pos hc n) hr
      (mul_nonneg (hs2_nonneg A) (hs2_nonneg B)) hsize h1
    have ht : (act A B (copies d n)).PosSemidef :=
      hρ.1.mul_mul_conjTranspose_same (Matrix.kronecker A B)
    refine (overlap_cut ht Q).trans ?_
    rw [form_act, trace_act_one]
    have h0 := (Complex.nonneg_iff.mp ht.trace_nonneg).1
    rw [show m / (8*r^2) = 2 * (m / (16*r^2)) by ring]
    linarith only [hx, mul_le_mul_of_nonneg_right hQ h0]
  rw [hρ.2, Complex.one_re, trace_identity_word_dim] at hb
  change s ≤ m / 8 * 1 + m / (8 * r ^ 2) * r ^ 2 at hb
  rw [show m / (8 * r^2) * r^2 = m / 8 by field_simp] at hb
  linarith

/-- A finite-block converse that needs only constant fidelity. -/
theorem budget_block_dim {d p n k : ℕ} (hd : 2 ≤ d) {c : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hcut : CutEstimateAt d p c n) (h : budgetBlockAt d n k (1/2)) :
    ((2:ℝ)^k)^(p+1) * c^n < (16:ℝ)^(p+1) * ((d:ℝ)^n)^p := by
  by_contra! hsize
  let m := (2:ℝ)^k
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨s, hs, hle⟩ := h
  have hb := budget_at_size hd hp hc hm hsize (fun {J} _ _ _ A size => by
    have hJ : (Fintype.card J : ℝ) = m := by simp [size, m]
    rw [← hJ]
    exact hcut A) hs
  change m * (1 - 1/2) ≤ s at hle
  linarith

theorem budget_block {p n k : ℕ} {c : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hcut : CutEstimate p c n) (h : budgetBlock n k (1/2)) :
    ((2:ℝ)^k)^(p+1) * c^n < (16:ℝ)^(p+1) * ((3:ℝ)^n)^p := by
  simpa only [Nat.cast_ofNat] using budget_block_dim (by decide : 2 ≤ 3) hp hc hcut h

theorem budget_upper_dim {d : ℕ} (hd : 2 ≤ d) {x : ℝ}
    (hx : Achievable (budgetBlockAt d) x) {p : ℕ} {c : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hcut : ∀ n, CutEstimateAt d p c n) :
    x ≤ ((p:ℝ) * Real.log d - Real.log c) / (((p:ℝ)+1) * Real.log 2) := by
  have hd0 : 0 < d := by omega
  have htwo := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hden : 0 < ((p:ℝ)+1) * Real.log 2 := by positivity
  rw [le_div_iff₀ hden]
  by_contra! hlt
  have ht : Tendsto (fun n : ℕ =>
      (x * (((p:ℝ)+1) * Real.log 2) - ((p:ℝ) * Real.log d - Real.log c)) * n)
      atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hlt)
  obtain ⟨n, hbig, k, hk, h⟩ := ((ht.eventually (eventually_gt_atTop
    (((p:ℝ)+1) * Real.log 16))).and (hx.2 (1/2) (by norm_num))).exists
  have hl := Real.log_lt_log (by positivity) (budget_block_dim hd hp hc (hcut n) h)
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hl
  simp only [Real.log_pow, Nat.cast_add, Nat.cast_one] at hl
  linarith only [hbig, hl, mul_le_mul_of_nonneg_right hk hden.le]

theorem budget_upper {x : ℝ} (hx : Achievable budgetBlock x) {p : ℕ} {c : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hcut : ∀ n, CutEstimate p c n) :
    x ≤ ((p:ℝ) * Real.log 3 - Real.log c) / (((p:ℝ)+1) * Real.log 2) := by
  simpa only [Nat.cast_ofNat] using budget_upper_dim (by decide : 2 ≤ 3) hx hp hc hcut

theorem moment_block {p n k : ℕ} {c : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hcut : CutEstimate p c n) (h : block 3 n k (1/2)) :
    ((2:ℝ)^k)^(p+1) * c^n < (16:ℝ)^(p+1) * ((3:ℝ)^n)^p :=
  budget_block hp hc hcut h.budget

theorem rate_le_budget_dim {d : ℕ} (hd : 2 ≤ d) {ok : ℕ → ℕ → ℝ → Prop}
    (h : ∀ n k ε, ok n k ε → budgetBlockAt d n k ε)
    {p : ℕ} {c : ℝ} (hp : 0 < p) (hc : 0 < c) (hcut : ∀ n, CutEstimateAt d p c n)
    (hn : 0 ≤ (p:ℝ) * Real.log d - Real.log c) :
    rate ok ≤ ((p:ℝ) * Real.log d - Real.log c) / (((p:ℝ)+1) * Real.log 2) := by
  have htwo := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hden : 0 < ((p:ℝ)+1) * Real.log 2 := by positivity
  apply csSup_le (s := insert 0 {r | Achievable ok r}) ⟨0,Set.mem_insert _ _⟩
  rintro x (rfl | hx)
  · exact div_nonneg hn hden.le
  have hy : Achievable (budgetBlockAt d) x := by
    refine ⟨hx.1, fun ε hε => ?_⟩
    filter_upwards [hx.2 ε hε] with n hh
    obtain ⟨k,hk,hok⟩ := hh
    exact ⟨k,hk,h n k ε hok⟩
  exact budget_upper_dim hd hy hp hc hcut

theorem rate_le_budget {ok : ℕ → ℕ → ℝ → Prop}
    (h : ∀ n k ε, ok n k ε → budgetBlock n k ε)
    {p : ℕ} {c : ℝ} (hp : 0 < p) (hc : 0 < c) (hcut : ∀ n, CutEstimate p c n)
    (hn : 0 ≤ (p:ℝ) * Real.log 3 - Real.log c) :
    rate ok ≤ ((p:ℝ) * Real.log 3 - Real.log c) / (((p:ℝ)+1) * Real.log 2) := by
  have hu := rate_le_budget_dim (by decide : 2 ≤ 3) h hp hc hcut (by simpa only [Nat.cast_ofNat] using hn)
  simpa only [Nat.cast_ofNat] using hu

theorem moment_rate {p : ℕ} {c : ℝ} (hp : 0 < p) (hc : 0 < c)
    (hcut : ∀ n, CutEstimate p c n)
    (hn : 0 ≤ (p:ℝ) * Real.log 3 - Real.log c) :
    D 3 ≤ ((p:ℝ) * Real.log 3 - Real.log c) / (((p:ℝ)+1) * Real.log 2) :=
  rate_le_budget (ok := block 3) (fun _ _ _ h => h.budget) hp hc hcut hn

/-- Turn an estimate for pure vectors in the support and one for the local
compression into the uniform bound on the mixed-state quadratic form. -/
theorem estimate_at_size {d : ℕ} (hd : 2 ≤ d) {p : ℕ} {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (hp : 0 < p)
    (moment : Matrix (word d n) (word d n) ℂ → ℝ)
    (hm : ∀ M, supported (copies d n) M → c^n * moment M ≤ (hs2 M)^p)
    {J : Type} [Fintype J] [DecidableEq J] {m : ℝ}
    (A : Matrix J (word d n) ℂ) (hf : ∃ Q : Matrix J J ℂ,
      hs2 (1-Q) ≤ m/16 ∧
      ∀ (B : Matrix J (word d n) ℂ) (M : Matrix (word d n) (word d n) ℂ),
      m * ((cut A Q B)ᴴ * M).trace.re^(2*p) ≤
        16 * (hs2 A * hs2 B)^p * moment M) :
    ∃ Q : Matrix J J ℂ, hs2 (1-Q) ≤ m/16 ∧ ∀ B : Matrix J (word d n) ℂ,
      m * (c * (pairRank d / d)^p)^n * ((d:ℝ)^n)^p * (form (copies d n) (cut A Q B))^p ≤
        16 * (hs2 A * hs2 B)^p := by
  obtain ⟨Q, he, ht⟩ := hf
  refine ⟨Q, he, fun B => ?_⟩
  let u := hs2 A * hs2 B
  have hu : 0 ≤ u := mul_nonneg (hs2_nonneg A) (hs2_nonneg B)
  let Z := cut A Q B
  let M := applyOp (copies d n) Z
  let f := form (copies d n) Z
  have hd0 : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr : 0 ≤ pairRank d := by
    have hd2 : 2 ≤ (d:ℝ) := by exact_mod_cast hd
    unfold pairRank
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  have eq : (pairRank d)^n * hs2 M = f := hs2_apply_copies_rank hd n Z
  have heff : (c * (pairRank d / d)^p)^n * ((d:ℝ)^n)^p = c^n * ((pairRank d)^n)^p := by
    rw [mul_pow c, mul_assoc, ← pow_mul, mul_comm p n, pow_mul, ← mul_pow, ← mul_pow,
      div_mul_cancel₀ _ hd0]
  rw [mul_assoc m, heff]
  have h0 : 0 ≤ f := form_nonneg (copies_state hd n).1 _
  change _ * f^p ≤ 16 * u^p
  rcases h0.eq_or_lt with hz | hpos
  · rw [← hz, zero_pow hp.ne', mul_zero]
    positivity
  apply le_of_mul_le_mul_right _ (pow_pos hpos p)
  have hx : m * f^(2*p) ≤ 16 * u^p * moment M := ht B M
  calc
    _ = (c^n * ((pairRank d)^n)^p) * (m * f^(2*p)) := by
      rw [mul_comm 2 p, pow_mul]; ring
    _ ≤ (c^n * ((pairRank d)^n)^p) * (16 * u^p * moment M) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = 16 * u^p * ((pairRank d)^n)^p * (c^n * moment M) := by ring
    _ ≤ 16 * u^p * ((pairRank d)^n)^p * (hs2 M)^p :=
      mul_le_mul_of_nonneg_left (hm M ⟨Z, rfl⟩) (by positivity)
    _ = _ := by rw [mul_assoc (16 * u^p), ← mul_pow, eq]

theorem estimate_of_pure_dim {d : ℕ} (hd : 2 ≤ d) {p : ℕ} {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (hp : 0 < p)
    (moment : Matrix (word d n) (word d n) ℂ → ℝ)
    (hm : ∀ M, supported (copies d n) M → c^n * moment M ≤ (hs2 M)^p)
    (hf : ∀ {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
      (A : Matrix J (word d n) ℂ), ∃ Q : Matrix J J ℂ,
      hs2 (1-Q) ≤ (Fintype.card J : ℝ)/16 ∧
      ∀ (B : Matrix J (word d n) ℂ) (M : Matrix (word d n) (word d n) ℂ),
      (Fintype.card J : ℝ) * ((cut A Q B)ᴴ * M).trace.re^(2*p) ≤
        16 * (hs2 A * hs2 B)^p * moment M) :
    CutEstimateAt d p (c * (pairRank d / d)^p) n := by
  intro J _ _ _ A
  exact estimate_at_size hd hc hp moment hm A (hf A)

theorem estimate_of_pure {p : ℕ} {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (hp : 0 < p)
    (moment : Matrix (word 3 n) (word 3 n) ℂ → ℝ)
    (hm : ∀ M, supported (copies 3 n) M → c^n * moment M ≤ (hs2 M)^p)
    (hf : ∀ {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
      (A : Matrix J (word 3 n) ℂ), ∃ Q : Matrix J J ℂ,
      hs2 (1-Q) ≤ (Fintype.card J : ℝ)/16 ∧
      ∀ (B : Matrix J (word 3 n) ℂ) (M : Matrix (word 3 n) (word 3 n) ℂ),
      (Fintype.card J : ℝ) * ((cut A Q B)ᴴ * M).trace.re^(2*p) ≤
        16 * (hs2 A * hs2 B)^p * moment M) :
    CutEstimate p c n := by
  intro J _ _ _ A
  have he : pairRank 3 / (3:ℕ) = 1 := by norm_num [pairRank]
  simpa only [he, one_pow, mul_one] using
    estimate_of_pure_dim (by decide : 2 ≤ 3) hc hp moment hm hf A

end E17
