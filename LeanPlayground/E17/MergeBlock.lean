module

public import LeanPlayground.E17.MergeAccuracy
public import LeanPlayground.E17.MergeCode
public import LeanPlayground.E17.MergeCollect
public import LeanPlayground.E17.MergePhysical

/-!
# A finite block using a bank of Bell pairs

The cost `a` counts actual Bell pairs. This statement consumes a concrete
continuation on `m` copies at dimension `k`, and constructs a finite LOCC
tree on the joint input, including the failure outcomes of both measurements.
-/

@[expose] public noncomputable section
namespace E17.Merge
open Matrix Estimate

private theorem sum_labels (d n : ℕ) (v : ℝ) :
    (∑ _ : Fin n → Labels d, (Fintype.card (Labels d) : ℝ)⁻¹ ^ n * v) = v := by
  have hp : (Fintype.card (Labels d) : ℝ) ≠ 0 := by positivity
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hp, one_pow, one_mul]

theorem compressed_block {d k a n m l : ℕ} (hk : 2 ≤ k) (hd : k < d)
    {r : ℝ} (hr : 0 < r) (hr' : r < ((d:ℝ)-2)/(d-1))
    (hg : ∀ x y z, x ≠ y → z ≠ y → signal d k r x y ⬝ᵥ signal d k r z y =
      if x = z then 1 else 1 - ((d : ℝ)-1)*r/(d-2))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη' : η ≤ 1)
    (S : Finset (Fin n → Bool)) (he : ∑ b ∈ Sᶜ, maskProb r b ≤ δ)
    (hc : ∑ b ∈ S, maskCost d b ≤ δ * (2 : ℝ) ^ a)
    {s : ℝ} (hs : Score l (copies k m) s) :
    ∃ t, Score l (par (copies 2 a) (copies d n)) t ∧
      (1-η) * (win (keepProb d k r) n m * s) - (2:ℝ)^l / η * (16*δ) ≤ t := by
  obtain ⟨v, P, W, hn, hps, hpi, hpm, hpe, hw, hf⟩ :=
    word_code (by omega : 3 ≤ d) hr hr' _ hg S
  have hm : ∀ y, mass (P y) ≤ δ * (Fintype.card (Out a) : ℝ) := by
    intro y
    simpa only [hpm, Out, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using
      (hpm y).trans_le hc
  obtain ⟨hp, ht⟩ := copies_state (by omega : 2 ≤ d) n
  have ht' : (copies d n).trace.re = 1 := by rw [ht, Complex.one_re]
  let value := win (keepProb d k r) n m * s
  have hnext (j : Fin n → Labels d) :
      Score l (filtered (copies d n) (fun xy => (W xy.2 *ᵥ v xy.1) j))
        ((Fintype.card (Labels d) : ℝ)⁻¹ ^ n * value) := by
    rw [hf]
    exact ideal hk hd hr hr' hs j
  obtain ⟨B, t, hb, hu, h⟩ := accurate hp ht' v hn P hps hpi hδ hm
    (fun x y h => (hpe x y h).trans_le he) W hw hnext hη hη'
  rw [sum_labels] at h
  exact ⟨_, physical _ v hn B hb t hu, h⟩

end E17.Merge
