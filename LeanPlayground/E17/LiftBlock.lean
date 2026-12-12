module

public import LeanPlayground.E17.LiftMix
public import LeanPlayground.E17.LiftBank

/-! One batch of coherent coordinate deletion with a variable yield. -/

@[expose] public noncomputable section
namespace E17.Weak.Lift

theorem produce {d : ℕ} (hd : 2 ≤ d) (n k : ℕ) [NeZero n]
    (hn : (d+1)*n+1 ≤ 2^k) :
    Produces d n k (@prob d n) out := by
  intro H _ _ T l f next
  let F (g : Picks d n) := ∑ b, (factors d b * bias g b ^ 2) * f (hits b)
  have he : (∑ z : Samples d n, prob z * f (out z)) = ((4*(d:ℝ))^n)⁻¹ * ∑ g, F g := by
    simp only [Fintype.sum_prod_type, prob, out, F, Finset.mul_sum, mul_assoc]
  rw [he]
  apply bank_convert_le (Option (Fin n × Fin (d+1))) (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.mul_comm]
    exact hn)
  have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  apply steer (fun i (x : word (d+1) n × H) => encode n i x.1)
    (fun i x => u_unit _ _) (fun (g : Picks d n) t y => guessCol g t y.1)
    ((4*(d:ℝ))^n) (by positivity) (fun t u y => bob_orth hd t u (symAt n y.1)) _ F
  intro g
  rw [steer_mix hd]
  exact read_many hd n g id (fun b => factors d b * bias g b ^ 2) T f next

end E17.Weak.Lift
