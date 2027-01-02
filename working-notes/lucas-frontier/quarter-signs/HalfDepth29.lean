import Resonance29
import Fork29

noncomputable section
namespace Granville.Rigidity29
open Real LayerPrimitive Envelope Audit28
variable {P Q R S : ℤ} {n m : ℕ} {a b : ℂ}

/-- In particular this applies to separated real roots. -/
theorem separated (hp : Admissible P Q) (hn : 10000 ≤ n)
    (hs : (P:ℂ)=a+b) (hq : (Q:ℂ)=a*b) (gap : ‖b‖+1 ≤ ‖a‖) :
    64 * B P Q^4 < (payload P Q n:ℝ) := by
  by_contra! sm
  have ab : ‖b‖ ≤ ‖a‖ := by linarith
  have top := resonance hp hn hs hq ab sm
  have ha : 0 < ‖a‖ := by linarith [norm_nonneg b]
  have l := log_le_log (by norm_num) (RationalTriple.heightFloor hp hs hq (le_refl _) ab)
  rw [log_pow,Nat.cast_ofNat] at l
  have p : 0 < log ‖a‖ := by linarith [log_two_gt_d9]
  have s : 100 ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  have t : (12:ℝ) < n.totient := by exact_mod_cast (show 12<n.totient by
    have := largeSlope hn; omega)
  have e : exp (((n:ℝ) - n.totient/12) * log ‖a‖) < ‖a‖^(n-1) := by
    apply (lt_log_iff_exp_lt (by positivity)).mp
    rw [log_pow,Nat.cast_sub (show 1≤n by omega),Nat.cast_one]
    exact mul_lt_mul_of_pos_right (by linarith) p
  apply (not_le_of_gt (top.trans_lt e))
  have z := norm_sub_norm_le (a^n) (b^n)
  rw [norm_pow,norm_pow] at z
  apply le_trans _ z
  rw [show n=(n-1)+1 by omega] -- simplify the exponent on the left too
  simp only [Nat.add_sub_cancel,pow_succ]
  nlinarith only [mul_le_mul_of_nonneg_left gap (pow_nonneg (norm_nonneg a) (n-1)),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg b) ab (n-1)) (norm_nonneg b)]

theorem half_unique (hp : Admissible P Q) (full : payload P Q n = m^2)
    (large : 64 * B P Q^4 < (payload P Q n:ℝ)) (bd : B R S ≤ B P Q)
    (dv : m ∣ (S*P^2-Q*R^2).natAbs) : S*P^2=Q*R^2 := by
  refine recover hp ?_ R S bd dv
  rw [full,Nat.cast_pow] at large
  by_contra! bound
  nlinarith only [large,pow_le_pow_left₀ (Nat.cast_nonneg m) bound 2]

#print axioms separated
#print axioms half_unique
end Granville.Rigidity29
