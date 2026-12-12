module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Counting subset sums of small values

On dyadic scales, bounded products of small values approximate any desired
negative log-norm up to a fixed additive error. Picking equally spaced targets
then gives a sequence of rapidly decreasing norms. All its subset sums are
distinct, giving a lower bound for the size of each sufficiently large box.
-/

@[expose] public section

namespace A36.HalfRank

open Filter Finset

private def digit (a : Bool) (z : ℂ) : ℂ := if a then z else 0

private theorem norm_digit_sub (a b : Bool) (z : ℂ) :
    ‖digit a z - digit b z‖ = if a = b then 0 else ‖z‖ := by
  cases a <;> cases b <;> simp [digit]

private theorem tail_bound {n : ℕ} (z : Fin n → ℂ)
    (hstep : ∀ i j, i < j → 4 * ‖z j‖ ≤ ‖z i‖)
    (a b : Fin n → Bool) (u : ℝ) (hu : 0 ≤ u) (hz : ∀ i, ‖z i‖ ≤ u) :
    ‖∑ i, (digit (a i) (z i) - digit (b i) (z i))‖ ≤ 2 * u := by
  induction n generalizing u with
  | zero => simpa using mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hu
  | succ n ih =>
    have ht := ih (fun i => z i.succ)
      (fun i j h => hstep _ _ (Fin.succ_lt_succ_iff.mpr h))
      (fun i => a i.succ) (fun i => b i.succ) (u / 4) (by positivity)
      (fun i => by linarith [hstep 0 i.succ (Fin.succ_pos i), hz 0])
    rw [Fin.sum_univ_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_digit_sub]
    split <;> linarith [hz 0]

private theorem subset_sum_injective {n : ℕ} (z : Fin n → ℂ)
    (hp : ∀ i, 0 < ‖z i‖) (hstep : ∀ i j, i < j → 4 * ‖z j‖ ≤ ‖z i‖) :
    Function.Injective (fun a : Fin n → Bool => ∑ i, digit (a i) (z i)) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro a b hab
    have ht : ∀ i j : Fin n, i < j → 4 * ‖z j.succ‖ ≤ ‖z i.succ‖ :=
      fun i j h => hstep _ _ (Fin.succ_lt_succ_iff.mpr h)
    dsimp only at hab
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (fun i => digit (b i) (z i))] at hab
    have h0 : a 0 = b 0 := by
      by_contra hne
      have he : digit (a 0) (z 0) - digit (b 0) (z 0) =
          ∑ i : Fin n, (digit (b i.succ) (z i.succ) - digit (a i.succ) (z i.succ)) := by
        rw [sum_sub_distrib]
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hab, add_comm])
      have hb := tail_bound (fun i : Fin n => z i.succ) ht (fun i => b i.succ)
        (fun i => a i.succ) (‖z 0‖ / 4) (by positivity)
        (fun i => by linarith [hstep 0 i.succ (Fin.succ_pos i)])
      rw [← he, norm_digit_sub, ite_eq_right hne] at hb
      linarith [hp 0]
    rw [h0] at hab
    have he := ih (fun i => z i.succ) (fun i => hp i.succ) ht
      (a₁ := fun i => a i.succ) (a₂ := fun i => b i.succ) (add_left_cancel hab)
    funext i
    exact Fin.cases h0 (fun j => congrFun he j) i

private theorem pack (B : ℕ → Set ℂ) (hmono : Monotone B) (h0 : 0 ∈ B 1)
    (hs : ∀ {ι : Type} [Fintype ι] {i j : ℕ} {f : ι → ℂ}, Fintype.card ι ≤ 2^j →
      (∀ k, f k ∈ B i) → (∑ k, f k) ∈ B (i+j))
    (hfinite : ∀ i, (B i).Finite)
    {k t j : ℕ} (ht : 1 ≤ t) (hk : k ≤ 2^j)
    {E Y : ℝ} (hE : 0 ≤ E) (hY : (E + Real.log 4) * k ≤ Y)
    (hfill : ∀ y : ℝ, 0 ≤ y → y ≤ Y →
      ∃ z ∈ B t, 0 < ‖z‖ ∧ y - E ≤ -Real.log ‖z‖ ∧ -Real.log ‖z‖ ≤ y) :
    2^k ≤ (B (t+j)).ncard := by
  have hD := add_pos_of_nonneg_of_pos hE (Real.log_pos (show (1 : ℝ) < 4 by norm_num))
  have ha (i : Fin k) := hfill ((E + Real.log 4) * (i.val : ℝ)) (by positivity)
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr i.isLt.le) hD.le).trans hY)
  choose z hB hp hlo hhi using ha
  have hstep (i l : Fin k) (hil : i < l) : 4 * ‖z l‖ ≤ ‖z i‖ := by
    refine (Real.log_le_log_iff (by have := hp l; positivity) (hp i)).mp ?_
    rw [Real.log_mul (by norm_num) (hp l).ne']
    have hn : (i.val : ℝ) + 1 ≤ l.val := by exact_mod_cast (show i.val + 1 ≤ l.val from hil)
    linarith [hhi i, hlo l, mul_le_mul_of_nonneg_left hn hD.le]
  have hinj := subset_sum_injective z hp hstep
  have hsub : Set.range (fun a : Fin k → Bool => ∑ i, digit (a i) (z i)) ⊆ B (t + j) := by
    rintro _ ⟨a, rfl⟩
    refine hs (i := t) (j := j) (by simpa using hk) ?_
    intro i
    unfold digit
    split
    · exact hB i
    · exact hmono ht h0
  have hb := Set.ncard_le_ncard hsub (hfinite _)
  rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fun] at hb
  simpa using hb

private def scale (d m : ℕ) : ℝ := 2 ^ (m*d) * (m : ℝ)

private theorem scale_pos {d m : ℕ} (hm : 1 ≤ m) : 0 < scale d m := by
  unfold scale
  positivity

private theorem scale_incr (d : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    scale d (m+1) ≤ (2^d * 2) * scale d m := by
  unfold scale
  rw [Nat.succ_mul, pow_add, Nat.cast_add, Nat.cast_one]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc
    _ ≤ (2 : ℝ)^(m*d) * 2^d * (2 * m) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

private theorem dyadic (B : ℕ → Set ℂ) {d K : ℕ} {c C : ℝ}
    (hsmall : ∀ᶠ N : ℕ in atTop, ∃ z ∈ B (K * N^2),
      Real.exp (-C * ((N:ℝ)^d * Real.log N)) ≤ ‖z‖ ∧
      ‖z‖ ≤ Real.exp (-c * ((N:ℝ)^d * Real.log N))) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m ≥ m₀, ∃ z ∈ B (K * 4^m), 0 < ‖z‖ ∧
      (c * Real.log 2) * scale d m ≤ -Real.log ‖z‖ ∧
      -Real.log ‖z‖ ≤ (C * Real.log 2) * scale d m := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp hsmall
  refine ⟨n+1, Nat.succ_pos _, ?_⟩
  intro m hm
  obtain ⟨z,hz,hl,hu⟩ := hn (2^m) ((Nat.le_of_succ_le hm).trans Nat.lt_two_pow_self.le)
  have hp := (Real.exp_pos _).trans_le hl
  have hpow : ((2^m)^2 : ℕ) = 4^m := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [hpow] at hz
  refine ⟨z,hz,hp,?_⟩
  rw [← Real.le_log_iff_exp_le hp] at hl
  rw [← Real.log_le_iff_le_exp hp] at hu
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, ← pow_mul] at hl hu
  unfold scale
  constructor <;> linarith

private theorem bounded_quotient {M : ℕ} {y s : ℝ} (hy : 0 ≤ y) (hs : 0 < s)
    (hb : y ≤ M * s) : ∃ h : ℕ, h ≤ M ∧ 0 ≤ y - h*s ∧ y - h*s ≤ s := by
  have h₁ := Nat.floor_le (div_nonneg hy hs.le)
  have h₂ := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (y/s))
  have h₃ := (le_div_iff₀ hs).mp h₁
  exact ⟨⌊y/s⌋₊, Nat.cast_le.mp (h₁.trans ((div_le_iff₀ hs).mpr hb)),
    sub_nonneg.mpr h₃, by linarith⟩

private theorem pow_mem (B : ℕ → Set ℂ) (h1 : 1 ∈ B 1)
    (hm : ∀ {i j : ℕ} {x y : ℂ}, x ∈ B i → y ∈ B j → x*y ∈ B (i+j))
    {x : ℂ} {b : ℕ} (hx : x ∈ B b) (n : ℕ) : x^n ∈ B (1+n*b) := by
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul, ← Nat.add_assoc]
    exact hm ih hx

private theorem budget {h M K m : ℕ} (hh : h ≤ M) :
    (1+M*K) * 4^m + (1+h*(K*4^m)) ≤ (1+M*K) * 4^(m+1) := by
  have ha : 1 ≤ 4^m := Nat.one_le_pow _ _ (by decide)
  have hb := Nat.mul_le_mul_right (K*4^m) hh
  rw [pow_succ]
  linarith only [ha, hb, Nat.zero_le (M*K*4^m)]

/-- Products of values from consecutive scales fill a long interval of negative log-norms
up to a fixed additive error. The product at each scale uses only bounded exponents. -/
private theorem fill (B : ℕ → Set ℂ) (hmono : Monotone B) (h1 : 1 ∈ B 1)
    (hm : ∀ {i j : ℕ} {x y : ℂ}, x ∈ B i → y ∈ B j → x*y ∈ B (i+j))
    {d K m₀ : ℕ} {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hm₀ : 1 ≤ m₀)
    (hsmall : ∀ m ≥ m₀, ∃ z ∈ B (K * 4^m), 0 < ‖z‖ ∧
      c * scale d m ≤ -Real.log ‖z‖ ∧ -Real.log ‖z‖ ≤ C * scale d m) :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ E : ℝ, 0 ≤ E ∧
      ∀ m ≥ m₀, ∀ y : ℝ, 0 ≤ y → y ≤ C * scale d m →
      ∃ z ∈ B (L * 4^m), 0 < ‖z‖ ∧ y - E ≤ -Real.log ‖z‖ ∧ -Real.log ‖z‖ ≤ y := by
  obtain ⟨M,hM⟩ := exists_nat_gt (C * (2^d * 2) / c)
  refine ⟨1+M*K, by omega, C * scale d m₀, (mul_pos hC (scale_pos hm₀)).le, ?_⟩
  intro m h
  induction m, h using Nat.le_induction with
  | base =>
    intro y hy hy'
    refine ⟨1, hmono (by exact Nat.one_le_iff_ne_zero.mpr (by positivity)) h1, ?_⟩
    simp [sub_nonpos.mpr hy', hy]
  | succ m hm' ih =>
    intro y hy hy'
    obtain ⟨x,hx,hxp,hxl,hxu⟩ := hsmall m hm'
    have hs := scale_pos (d := d) (hm₀.trans hm')
    have hbound : y ≤ M * -Real.log ‖x‖ := calc
      _ ≤ C * ((2^d * 2) * scale d m) :=
        hy'.trans (mul_le_mul_of_nonneg_left (scale_incr d (hm₀.trans hm')) hC.le)
      _ = C * (2^d * 2) * scale d m := (mul_assoc _ _ _).symm
      _ ≤ (M : ℝ) * c * scale d m :=
        mul_le_mul_of_nonneg_right ((div_lt_iff₀ hc).mp hM).le hs.le
      _ ≤ M * -Real.log ‖x‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hxl (by positivity)
    obtain ⟨h,hh,hr,hr'⟩ := bounded_quotient hy ((mul_pos hc hs).trans_le hxl) hbound
    obtain ⟨z,hz,hzp,hzl,hzu⟩ := ih _ hr (hr'.trans hxu)
    refine ⟨z*x^h, hmono (budget hh) (hm hz (pow_mem B h1 hm hx h)), ?_⟩
    rw [norm_mul, norm_pow, Real.log_mul hzp.ne' (pow_ne_zero _ hxp.ne'), Real.log_pow]
    exact ⟨by positivity, by linarith, by linarith⟩

private theorem four_pow (m s : ℕ) : (4^m)^s = (2 : ℕ)^(m*(2*s)) := by
  rw [show 4 = 2^2 from rfl, ← pow_mul, ← pow_mul, Nat.mul_left_comm 2 m s]

private theorem cost {G m s : ℕ} (hm : G ≤ m) :
    G * (4^m)^s + 1 ≤ 2^((1+2*s) * 4^m) := by
  have h4 : 1 ≤ (4^m)^s := Nat.one_le_pow _ _ (by positivity)
  have hm' : m < 2^m := Nat.lt_two_pow_self
  have hm'' := hm'.le.trans (Nat.pow_le_pow_left (show 2 ≤ 4 by decide) m)
  calc
    _ ≤ (G+1) * (4^m)^s := by rw [Nat.succ_mul]; omega
    _ ≤ 2^m * (4^m)^s := Nat.mul_le_mul_right _ (by omega)
    _ = 2^((1+2*s)*m) := by rw [four_pow, ← pow_add]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hm'')

private theorem room {d m s G : ℕ} {D C : ℝ} (hD : 0 ≤ D) (hC : 0 < C)
    (hd : 2*s ≤ d) (hm : D * (G+1) / C ≤ m) :
    D * ((G * (4^m)^s + 1 : ℕ) : ℝ) ≤ C * scale d m := by
  have h4 : 1 ≤ (4^m)^s := Nat.one_le_pow _ _ (by positivity)
  have hb : G * (4^m)^s + 1 ≤ (G+1) * (4^m)^s := by rw [Nat.succ_mul]; omega
  calc
    _ ≤ D * (((G+1) * (4^m)^s : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) hD
    _ = D * (G+1) * 2^(m*(2*s)) := by
      rw [four_pow]
      push_cast
      ring
    _ ≤ ((m : ℝ)*C) * 2^(m*d) := by
      exact mul_le_mul ((div_le_iff₀ hC).mp hm)
        (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left m hd)) (by positivity) (by positivity)
    _ = C * scale d m := by unfold scale; ring

/-- Small values at every integer scale impose a strict lower bound on the
growth exponent of a family of finite boxes closed under products and short sums. -/
theorem digits {d r : ℕ} (B : ℕ → Set ℂ) (hmono : Monotone B)
    (h0 : 0 ∈ B 1) (h1 : 1 ∈ B 1)
    (hm : ∀ {i j : ℕ} {x y : ℂ}, x ∈ B i → y ∈ B j → x*y ∈ B (i+j))
    (hs : ∀ {ι : Type} [Fintype ι] {i j : ℕ} {f : ι → ℂ}, Fintype.card ι ≤ 2^j →
      (∀ k, f k ∈ B i) → (∑ k, f k) ∈ B (i+j))
    (hfinite : ∀ i, (B i).Finite)
    (hcard : ∃ C : ℕ, ∀ i ≥ 1, (B i).ncard ≤ 2^(C * i^(r+1)))
    (hsmall : ∃ K : ℕ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ N : ℕ in atTop, ∃ z ∈ B (K * N^2),
      Real.exp (-C * ((N:ℝ)^d * Real.log N)) ≤ ‖z‖ ∧
      ‖z‖ ≤ Real.exp (-c * ((N:ℝ)^d * Real.log N))) : d < 2 * (r + 1) := by
  by_contra! hd
  obtain ⟨K,c,C,hc,hC,hs'⟩ := hsmall
  obtain ⟨m₀,hm₀,hdy⟩ := dyadic B hs'
  have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨L,hL,E,hE,hfill⟩ := fill B hmono h1 hm (mul_pos hc hl) (mul_pos hC hl) hm₀ hdy
  obtain ⟨H,hH⟩ := hcard
  let J := 1+2*(r+1)
  let G := H * (L+J)^(r+1)
  obtain ⟨n,hn⟩ := exists_nat_gt ((E + Real.log 4) * (G+1) / (C * Real.log 2))
  let m := max n (max m₀ G)
  have hmn : n ≤ m := le_max_left _ _
  have hm₁ : m₀ ≤ m := le_max_of_le_right (le_max_left _ _)
  have hm₂ : G ≤ m := le_max_of_le_right (le_max_right _ _)
  have hD := add_nonneg hE (Real.log_pos (show (1 : ℝ) < 4 by norm_num)).le
  have hk := room (G := G) hD (mul_pos hC hl) hd (hn.le.trans (Nat.cast_le.mpr hmn))
  have ht : 1 ≤ L * 4^m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlow := pack B hmono h0 hs hfinite ht (cost hm₂) hE hk (hfill m hm₁)
  have hupp := hH (L * 4^m + J * 4^m) (ht.trans (Nat.le_add_right _ _))
  rw [← Nat.add_mul, mul_pow, ← Nat.mul_assoc, Nat.add_mul] at hupp
  exact (Nat.pow_lt_pow_right (show 1 < 2 by decide)
    (Nat.lt_succ_self (G * (4^m)^(r+1)))).not_ge (hlow.trans hupp)

end A36.HalfRank
