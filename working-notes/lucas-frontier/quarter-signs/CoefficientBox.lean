import RationalBudget
import LucasArch27
import OldBound

namespace Granville.RationalTriple
open OAI.NumberTheory.ABC.Effective LayerPrimitive

def price (n : ℕ) : ℕ := 4*n/(n.totient-8)+1

/-- Integer formula. No real-valued parameters or unknown constants. -/
def volume (n : ℕ) : ℕ :=
  let w : ℕ := 2^(64000 * price n)
  let k : ℕ := 2^(w^50)
  let T : ℕ := 2^(k^3)
  2^(2*(T+4*n))

theorem schedule {n : ℕ} (hn : 30 < n) :
    0 < 1/(price n:ℝ) ∧ 1/(price n:ℝ) < 1/2 ∧
    4*(n:ℝ)*(1/(price n:ℝ)) ≤ n.totient-(8:ℝ) ∧
    box (1/(price n:ℝ)) n = volume n := by
  have t := phiTwelve hn
  have h : 4*n < (n.totient-8)*price n :=
    Nat.lt_mul_div_succ (4*n) (by omega : 0<n.totient-8)
  have j : 2 < price n := by
    have u := Nat.totient_lt n (by omega)
    by_contra! e
    have := Nat.mul_le_mul_left (n.totient-8) e
    omega
  have p : (2:ℝ) < price n := by exact_mod_cast j
  have jp : (0:ℝ) < price n := by linarith
  refine ⟨by positivity, one_div_lt_one_div_of_lt (by norm_num) p, ?_, ?_⟩
  · rw [← mul_div_assoc, mul_one, div_le_iff₀ jp, ← Nat.cast_ofNat (n := 8),
        ← Nat.cast_sub (by omega : 8 ≤ n.totient)]
    exact_mod_cast h.le
  · have eq : 64000 / (1 / (price n:ℝ)) = ↑(64000*price n:ℕ) := by
      push_cast
      rw [one_div, div_inv_eq_mul]
    unfold box heightThreshold digitCount wittLength
    rw [eq,Nat.ceil_natCast]
    rfl

/-- Every possible failure above 30 is bounded in BOTH coefficients. -/
theorem coefficients {P Q : ℤ} {n : ℕ} (hp : Admissible P Q) (hn : 30 < n)
    (fail : ¬HasWitness P Q n) :
    P.natAbs ≤ 2*volume n ∧ Q.natAbs ≤ volume n ^ 2 := by
  obtain ⟨r,t,H,hs,hq,h1,hr,ht,hP,hQ,hd,hv,hu,hc⟩ := arch hp hn
  have ho := old_bound hp hn r t hs hq H h1 hr ht
  obtain ⟨a,b,c,pa,pb,s,co,rad,l,u⟩ := bridge hp hn fail
  obtain ⟨ep,es,fit,eq⟩ := schedule hn
  have bound := cap hn h1 ep es fit pa pb s co (hc c l u)
    (budget hn h1 hv hQ hd hu ho rad)
  rw [eq] at bound
  constructor
  · exact_mod_cast hP.trans (mul_le_mul_of_nonneg_left bound (by norm_num))
  · exact_mod_cast hQ.trans (pow_le_pow_left₀ (by linarith : 0 ≤ H) bound 2)

#print axioms coefficients
end Granville.RationalTriple
