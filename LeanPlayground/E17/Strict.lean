module

public import LeanPlayground.E17.LiftBlock
public import LeanPlayground.E17.LiftLaw
public import LeanPlayground.E17.LiftTransfer
public import LeanPlayground.E17.DistanceRate

/-!
# The rescaled rate increases strictly

An elementary deletion protocol from dimension d+1 to d has success rate
(d−1)/d. Coherent selection of the deleted coordinate improves that ratio
strictly even when all the singlets used in the selection step are charged
to the protocol. In particular no finite dimension attains the limit.
-/

@[expose] public noncomputable section
namespace E17
open Filter
open scoped Topology

namespace Weak.Lift

/-- This is an unassisted rate comparison. The seed is internal to transfer. -/
theorem strict_transfer {d : ℕ} (hd : 2 ≤ d) :
    fraction d * E17.D d < E17.D (d+1) := by
  obtain ⟨n,k,hn,hk,hsize,hgain⟩ := size_choice hd
  have : NeZero n := ⟨hn.ne'⟩
  have hc : 0 < (cost d n k : ℝ) := Nat.cast_pos.mpr (by unfold cost; omega)
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hf : fraction d < 1 := by
    rw [fraction, div_lt_iff₀ (by linarith : 0 < (d:ℝ))]
    linarith
  have hm := hgain.trans_le (prob_gain hd n)
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hf ((lt_div_iff₀ hc).mpr hm))
  obtain ⟨hx1,hxp⟩ := lt_min_iff.mp hx'
  have hx0 := (fraction_bounds hd).1.trans hx
  have hr := transfer hd hk hn (produce hd n k hsize) (prob_nonneg hd) (prob_mass hd n)
    hx0 hx1.le ((lt_div_iff₀ hc).mp hxp)
  have hp : 0 < E17.D d := lt_of_lt_of_le
    (div_pos zero_lt_one (by linarith : 0 < (d:ℝ)-1)) (distill_lower hd)
  exact (mul_lt_mul_of_pos_right hx hp).trans_le hr

end Weak.Lift

theorem distill_step_strict {d : ℕ} (hd : 2 ≤ d) :
    ((d:ℝ)-1) * D d < (d:ℝ) * D (d+1) := by
  have h := Weak.Lift.strict_transfer hd
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  rwa [fraction, div_mul_eq_mul_div, div_lt_iff₀ hp, mul_comm (D _)] at h

theorem distill_strict :
    StrictMonoOn (fun d : ℕ => ((d:ℝ)-1) * D d) (Set.Ici 2) := by
  intro d hd e he h
  have hs : ((d:ℝ)-1) * D d < (((d+1:ℕ):ℝ)-1) * D (d+1) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using distill_step_strict hd
  exact hs.trans_le (distill_monotone (Set.mem_Ici.mpr ((Set.mem_Ici.mp hd).trans
    (Nat.le_succ d))) he (Nat.succ_le_of_lt h))

theorem LOCC_strict :
    StrictMonoOn (fun d : ℕ => ((d:ℝ)-1) * LOCC d) (Set.Ici 2) := by
  intro d hd e he h
  dsimp only
  rw [LOCC_eq hd, LOCC_eq he]
  exact distill_strict hd he h

theorem below_limit {d : ℕ} (hd : 2 ≤ d) : ((d:ℝ)-1) * LOCC d < L := by
  rw [LOCC_eq hd]
  have hs : 2 ≤ d+1 := by omega
  exact (distill_strict hd hs (Nat.lt_succ_self d)).trans_le (scaled_le_limit hs)

/-- A description of the limit directly in terms of the operational rate. -/
theorem limit_supremum :
    L = sSup ((fun d : ℕ => ((d:ℝ)-1) * LOCC d) '' Set.Ici 2) := by
  unfold L
  congr 1
  apply Set.image_congr
  intro d hd
  simp only [LOCC_eq hd]

end E17
