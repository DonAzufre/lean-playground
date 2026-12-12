module

public import LeanPlayground.E17.MergeGram
public import LeanPlayground.E17.MergeTensor
public import LeanPlayground.E17.MergeFilter
public import LeanPlayground.E17.MergeLetters

/-! # Compressible measurements on words of antisymmetric pairs -/

@[expose] public noncomputable section
namespace E17.Merge
open Matrix
variable {d n : ℕ} {L : Type} [Fintype L]

/-- Encoders need only agree on both indices of each nonzero matrix element. -/
private theorem support (x y : word d n × word d n) (h : copies d n x y ≠ 0) :
    (∀ i, letters x.1 i ≠ letters x.2 i) ∧ (∀ i, letters y.1 i ≠ letters y.2 i) := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    change (Fin d × word d n) × (Fin d × word d n) at x y
    change rho d (x.1.1, x.2.1) (y.1.1, y.2.1) *
      copies d n (x.1.2, x.2.2) (y.1.2, y.2.2) ≠ 0 at h
    obtain ⟨hx, hy⟩ := ih _ _ (right_ne_zero_of_mul h)
    have hl := left_ne_zero_of_mul h
    constructor
    · refine Fin.cases ?_ hx
      change x.1.1 ≠ x.2.1
      intro he
      exact hl (by simp [rho, wedge, he, and_comm])
    · refine Fin.cases ?_ hy
      change y.1.1 ≠ y.2.1
      intro he
      exact hl (by simp [rho, wedge, he])

abbrev Message (d n : ℕ) := Fin n → Option (Fin d)

/-- The encoding is independent of Bob's word. The projector and the
decoding map may depend on that word, without revealing its letters. -/
theorem word_code (hd : 3 ≤ d) {r : ℝ} (hr : 0 < r) (hr' : r < ((d : ℝ)-2)/(d-1))
    (Y : Fin d → Fin d → L → ℝ)
    (hg : ∀ x y z, x ≠ y → z ≠ y →
      Y x y ⬝ᵥ Y z y = if x = z then 1 else 1 - ((d : ℝ)-1)*r/(d-2))
    (S : Finset (Fin n → Bool)) :
    ∃ (φ : word d n → Message d n → ℝ)
      (P : word d n → Matrix (Message d n) (Message d n) ℝ)
      (W : word d n → Matrix (Fin n → L) (Message d n) ℝ),
      (∀ x, energy (φ x) = 1) ∧ (∀ y, (P y)ᵀ = P y) ∧ (∀ y, P y * P y = P y) ∧
      (∀ y, mass (P y) = ∑ b ∈ S, maskCost d b) ∧
      (∀ x y, (copies d n (x,y) (x,y)).re ≠ 0 →
        energy (φ x - P y *ᵥ φ x) = ∑ b ∈ Sᶜ, maskProb r b) ∧
      (∀ y, Contractive (W y)) ∧
      (∀ j, filtered (copies d n) (fun xy => (W xy.2 *ᵥ φ xy.1) j) =
        filtered (copies d n) (fun xy => ∏ i, Y (letters xy.1 i) (letters xy.2 i) (j i))) := by
  obtain ⟨v, Q, U, hn, hs, hi, ht, he, hu, hu'⟩ := gram_code hd hr hr' Y hg
  let C (x : word d n) := fun i => v (letters x i)
  let A (y : word d n) := fun i => Q (letters y i)
  let B (y : word d n) := fun i => U (letters y i)
  refine ⟨fun x => pureVec (C x), fun y => typicalProj (A y) S, fun y => tens (B y),
    fun x => energy_pure _ (fun _ => hn _), fun y => typicalProj_symm _ _ (fun _ => hs _),
    fun y => typicalProj_idem _ _ (fun _ => hi _),
    fun y => typicalProj_mass _ _ (fun _ => hs _) (fun _ => hi _) (fun _ => ht _), ?_, ?_, ?_⟩
  · exact fun x y h => typicalProj_tail _ _ (fun _ => hs _) (fun _ => hi _) _
      (fun _ => hn _) (fun i => he _ _ (letters_ne x y h i))
  · intro y
    apply tens_contractive
    intro t
    simp [B, hu, Matrix.add_mul, Matrix.mul_add, hi]
  · intro j
    have eq (x : word d n × word d n) (hx : ∀ i, letters x.1 i ≠ letters x.2 i) :
        (tens (B x.2) *ᵥ pureVec (C x.1)) j =
        ∏ i, Y (letters x.1 i) (letters x.2 i) (j i) := by
      rw [tens_mulVec, pureVec]
      exact Finset.prod_congr rfl fun i _ => congrFun (hu' _ _ (hx i)) (j i)
    ext x y
    simp only [filtered, Matrix.of_apply]
    by_cases h : copies d n x y = 0
    · rw [h, mul_zero, mul_zero]
    · obtain ⟨hx, hy⟩ := support x y h
      rw [eq x hx, eq y hy]

end E17.Merge
