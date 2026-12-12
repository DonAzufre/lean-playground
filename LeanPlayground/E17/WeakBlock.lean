module

public import LeanPlayground.E17.WeakRead
public import LeanPlayground.E17.WeakMeasure
public import LeanPlayground.E17.WeakRepeat
public import LeanPlayground.E17.WeakLaw

/-!
# From one weak measurement to a heralded block of singlets

A shared maximally entangled register with n+1 labels is consumed once.
The two parties apply a common test to each of their n pairs, selected
using the sign record. Comparing the bits identifies all the successes.
-/

@[expose] public noncomputable section
namespace E17.Weak
open Matrix

theorem copies_sectors (n : ℕ) :
    copies 4 n = (1/3:ℝ)^n • ∑ e, sectors n e := by
  induction n with
  | zero =>
    change trivialPair = (1/3:ℝ)^0 • (∑ _ : Fin 0 → Fin 3, trivialPair)
    simp
  | succ n ih =>
    rw [copies_succ, rho_sectors, ih, ← Equiv.sum_comp
      (Fin.consEquiv (n := n) (fun _ => Fin 3)), Fintype.sum_prod_type]
    change par _ _ = (1/3:ℝ)^(n+1) • ∑ a : Fin 3, ∑ e : Fin n → Fin 3,
      par (sector a) (sectors n e)
    ext x y
    simp only [Matrix.smul_apply, par, Matrix.of_apply, Matrix.sum_apply,
      Complex.real_smul, Complex.ofReal_pow, pow_succ, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring

def inputSign : (n : ℕ) → Fin n → word 4 n → ℝ
  | 0, i, _ => Fin.elim0 i
  | n+1, i, x => Fin.cases (q x.1) (fun j => inputSign n j x.2) i

theorem input_unit (n : ℕ) (i : Fin n) (x : word 4 n) :
    inputSign n i x * inputSign n i x = 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact q_unit x.1
    | succ j => exact ih j x.2

theorem input_sector (n : ℕ) (e : Fin n → Fin 3) (x y : word 4 n × word 4 n)
    (h : sectors n e x y ≠ 0) (i : Fin n) :
    inputSign n i x.1 * inputSign n i x.2 = sign (e i) ∧
    inputSign n i y.1 * inputSign n i y.2 = sign (e i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    change sector (e 0) (x.1.1,x.2.1) (y.1.1,y.2.1) *
      sectors n (fun j => e j.succ) (x.1.2,x.2.2) (y.1.2,y.2.2) ≠ 0 at h
    have hh := mul_ne_zero_iff.mp h
    cases i using Fin.cases with
    | zero => exact sector_sign _ _ _ hh.1
    | succ j => exact ih _ _ _ hh.2 j

variable {H : Type} [Fintype H] [DecidableEq H]

def coefficient {n : ℕ} (g : Fin n → Bool) (e : Fin n → Fin 3) : ℝ :=
  (1/3:ℝ)^n * amp g (fun i => sign (e i))^2

omit [Fintype H] [DecidableEq H] in
theorem filter_mix (n : ℕ) (T : Bi H) (g : Fin n → Bool) :
    weakFilter (fun i (x : word 4 n × H) => inputSign n i x.1) g (par (copies 4 n) T) =
      ∑ e, coefficient g e • par (sectors n e) T := by
  rw [copies_sectors]
  ext x y
  simp only [weakFilter, par, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    Complex.real_smul, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : sectors n e (x.1.1,x.2.1) (y.1.1,y.2.1) = 0
  · simp [h]
  have hx := funext fun i => (input_sector n e _ _ h i).1
  have hy := funext fun i => (input_sector n e _ _ h i).2
  rw [hx, hy, coefficient, sq]
  push_cast
  ring

theorem weak_block (n a : ℕ) [NeZero n] (hn : n+1 = 2^a) :
    Assisted 4 n a (@weight n) yieldCount := by
  intro H _ _ T k f next
  let F (g : Fin n → Bool) := ∑ e, coefficient g e * f (count g e)
  have he : (∑ w : Outcome n, weight w * f (yieldCount w)) = avg F := by
    simp only [Fintype.sum_prod_type, avg, F, weight, yieldCount, coefficient, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun e _ => by ring
  rw [he]
  apply bank_convert hn
  apply weak_measure (fun i (x : word 4 n × H) => inputSign n i x.1)
    (fun i x => input_unit n i x.1) _ F
  intro g
  rw [filter_mix]
  exact read_all n g id (coefficient g) T f next

end E17.Weak
