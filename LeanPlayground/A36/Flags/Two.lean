module

public import LeanPlayground.A36.Flags.Extremes
public import LeanPlayground.A36.Flags.Density
public import LeanPlayground.A36.Flags.Dimension
public import LeanPlayground.A36.Flags.Shape
public import LeanPlayground.A36.HalfRank.Basis
public import LeanPlayground.A36.HalfRank.Lower
public import LeanPlayground.A36.HalfRank.Totient

/-!
# An obstruction from a prime-power divisor

If p is a prime divisor, the total excess in each of the two Fourier
supports is at most n (1−1/p)² / 4. The two central slices cannot both
use the extra observation allowed by reflection. The resulting strict
obstruction applies in particular to all orders with two prime divisors.
-/

@[expose] public section

namespace A36.Flags

open Finset

/-- A necessary condition involving only the order of the cycle. -/
def Obstruction (n : ℕ) [NeZero n] : Prop :=
  ∃ (S T U Y : Finset (ZMod n)) (a b : ℕ),
    Band S T a ∧ Band U Y b ∧ Disjoint T Y ∧ n.totient ≤ 4*(a+b)

/-- Use the same set of independent coordinates for the lower bound
and for the construction of the two extremal supports. -/
theorem obstruction {n : ℕ} [NeZero n] (hn : 2 < n) (ho : Odd n) (hm : ¬ IsPrimePow n)
    (t : ℝ) (ht : t ≠ 0) (hu : Uniform (phase (n := n) t)) : Obstruction n := by
  obtain ⟨hl,hdiv⟩ := HalfRank.totient_lower hn ho hm
  obtain ⟨r,θ,_,hi,hsub,ha⟩ := HalfRank.phase_basis ho (by omega) t hu
  have hr := HalfRank.phase_lower hn hl ht θ ha
  choose s hs using hsub
  have he : (fun i => phase t (s i)) = θ := funext hs
  obtain ⟨S,T,U,Y,a,b,hS,hU,hTU,hab⟩ := extremes t hu s (he.symm ▸ hi)
  exact ⟨S,T,U,Y,a,b,hS,hU,hTU,by omega⟩

theorem Band.density_bound {n p d : ℕ} [NeZero n] [NeZero p] (hp : Odd p)
    (hp1 : 1 < p) (hd : d*p = n) {S T : Finset (ZMod n)} {a : ℕ} (h : Band S T a) :
    2*p*T.card ≤ (p-1)*n := by
  rw [← h.size]
  exact density hp S _ (h.sparse p d hp1 hd)

theorem prime_obstruction {m d p : ℕ} [NeZero m] [NeZero p] [NeZero (d*p)]
    [Fact p.Prime] (hm : Odd m) (hp : Odd p) (hd : ∃ k, d = p ^ k)
    (hc : m.Coprime (d*p)) (h4 : 4 ∣ (m*(d*p)).totient)
    (h : Obstruction (m*(d*p))) :
    p^2 * (m*(d*p)).totient ≤ (p-1)^2 * (m*(d*p)) := by
  obtain ⟨S,T,U,Y,a,b,hS,hU,hTU,hab⟩ := h
  have hp' : p.Prime := Fact.out
  have H {A B : Finset (ZMod (m*(d*p)))} {u : ℕ} (hA : Band A B u) :
      2*u ≤ (∑ l, (slice hc B l - d*(p+1)/2)) +
        (if d*(p+1)/2 < slice hc B 0 then 1 else 0) := by
    obtain ⟨f,hf,he,hs,ht⟩ := hA.space
    simpa only [Fintype.card_fin] using dimension hm hp hd hc A B hA.even
      (hA.sparse p (m*d) hp'.one_lt (Nat.mul_assoc _ _ _)) f hf he hs ht
  by_contra! hlt
  have small {A B : Finset (ZMod (m*(d*p)))} {u : ℕ} (hA : Band A B u) :
      4*(∑ l, (slice hc B l - d*(p+1)/2)) < (m*(d*p)).totient := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (p^2))
    rw [← mul_assoc, mul_comm (p^2)]
    exact (capacity hc hp B (hA.density_bound hp hp'.one_lt (Nat.mul_assoc m d p))).trans_lt hlt
  have := central (d := d) (p := p) hc T Y hTU
  have h1 := H hS
  have h2 := H hU
  have h3 := small hS
  have h5 := small hU
  omega

/-- Two different odd prime factors, with arbitrary positive exponents. -/
theorem no_two {n : ℕ} [NeZero n] (hn : 5 ≤ n) (ho : Odd n) (hm : ¬ IsPrimePow n)
    (hc : n.primeFactors.card ≤ 2) (h : Obstruction n) : False := by
  have h4 := (HalfRank.totient_lower (by omega) ho hm).2
  obtain ⟨p,q,a,b,hp,hq,hpq,rfl⟩ := shape_two hn ho hm hc
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hcop := ((Nat.coprime_primes hq hp).mpr hpq.ne').pow (b+1) (a+1)
  rw [pow_succ p a] at hcop
  obtain ⟨hm',hd⟩ := Nat.odd_mul.mp ho
  exact (two_primes (a := a) (b := b) hp hq hpq).not_ge
    (prime_obstruction hm' (Nat.odd_mul.mp hd).2 ⟨a,rfl⟩ hcop h4 h)

end A36.Flags
