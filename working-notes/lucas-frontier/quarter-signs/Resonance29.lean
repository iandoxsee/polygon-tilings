import Rigidity29
import Pressure28

noncomputable section
namespace Granville.Rigidity29
open Real LayerPrimitive Envelope OldBound ExceptionAudit Audit28 Finset LucasContact
variable {P Q : ℤ} {n : ℕ} {a b : ℂ}
set_option maxHeartbeats 800000

private lemma logCost (hn : 10000 ≤ n) :
    log (n:ℝ) ≤ 0.2 * (n.sqrt:ℝ) := by
  have s : (100:ℝ) ≤ n.sqrt := by exact_mod_cast (show 100 ≤ n.sqrt by
    apply Nat.le_sqrt'.mpr; exact hn)
  have up : (n:ℝ) < ((n.sqrt:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' n
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have l := log_le_log np up.le
  have v := log_le_sub_one_of_pos (show 0 < ((n.sqrt:ℝ)+1)/2^6 by positivity)
  rw [log_div (by positivity) (by positivity), log_pow] at v
  rw [log_pow] at l
  norm_num at v l
  linarith [log_two_lt_d9]

/-- A primitive part small even at half depth forces exponentially close
return of the root ratio. No assumption on multiplicities or on abc. -/
theorem resonance (hp : Admissible P Q) (hn : 10000 ≤ n)
    (hs : (P:ℂ)=a+b) (hq : (Q:ℂ)=a*b) (ab : ‖b‖ ≤ ‖a‖)
    (small : (payload P Q n:ℝ) ≤ 64 * B P Q^4) :
    ‖a^n-b^n‖ ≤ exp (((n:ℝ) - n.totient/12) * log ‖a‖) := by
  have h0 : 0<n := by omega
  have nz : a*b ≠ 0 := by rw [← hq]; exact_mod_cast hp.2.1
  obtain ⟨ax,bx⟩ := mul_ne_zero_iff.mp nz
  have pa := norm_pos_iff.mpr ax
  have l := log_le_log (by norm_num) (RationalTriple.heightFloor hp hs hq (le_refl _) ab)
  rw [log_pow,Nat.cast_ofNat] at l
  have r : 9*(n.sqrt:ℝ) ≤ n.totient := by exact_mod_cast largeSlope hn
  have s : (100:ℝ) ≤ n.sqrt := by exact_mod_cast (show 100 ≤ n.sqrt by
    apply Nat.le_sqrt'.mpr; exact hn)
  have cost : log (n:ℝ) ≤ ((n.totient:ℝ)/12-2)*log ‖a‖ := by
    have x : 0.345 ≤ log ‖a‖ := by linarith [log_two_gt_d9]
    have y : 0 ≤ (n.totient:ℝ)/12-2 := by linarith
    linarith only [mul_le_mul_of_nonneg_left x y,logCost hn,r,s]
  have major := surplus (by omega : 30<n) l (Or.inl hn)
  have u := B_le hs hq
  rw [max_eq_left ab] at u
  have pl : (last P Q n:ℝ) ≤ n * (2^6 * ‖a‖^8 : ℝ) := by
    have p : last P Q n ≤ n * payload P Q n :=
      (Audit27.split n (last P Q n)).le.trans
        (Nat.mul_le_mul_right _ (Nat.le_of_dvd h0 (Nat.gcd_dvd_left ..)))
    have t := Nat.cast_le (α:=ℝ) |>.mpr p
    rw [Nat.cast_mul] at t
    refine t.trans (mul_le_mul_of_nonneg_left (small.trans ?_) (by positivity))
    have g := pow_le_pow_left₀ (zero_le_one.trans (B_ge hp)) u 4
    linarith only [g]
  have old := compress (show 0<Envelope.scale n by unfold Envelope.scale; omega) pa bx ab (by omega : 1<n)
  rw [← decompose _ bx h0, ← mul_prod_erase _ (fun i => ‖piece a b i‖)
    (Nat.mem_divisors.mpr ⟨dvd_refl n,h0.ne'⟩), ← exact_piece hp (by omega) a b hs hq]
  refine (mul_le_mul pl old (by positivity) (by positivity)).trans ?_
  have np : 0 < (n:ℝ) := by exact_mod_cast h0
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_exp,log_mul np.ne' (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow]
  norm_num
  linarith only [cost,major]

#print axioms resonance
end Granville.Rigidity29
