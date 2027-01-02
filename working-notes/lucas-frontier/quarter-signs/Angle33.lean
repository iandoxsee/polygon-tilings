import HalfDepth29

namespace Granville.Angle33
open Audit28 Rigidity29 ExceptionAudit LayerPrimitive

/-- One small rational interval gives a lower bound simultaneously at
every denominator through N. The numerator a and test integer k are signed. -/
theorem farey {a k : ℤ} {b N n : ℕ} {x : ℝ}
    (cp : IsCoprime a (b:ℤ)) (lo : 0<n) (hi : n ≤ N) (big : N < b)
    (near : |(b:ℝ)*x-a| * (2*N) < 1) :
    1 < 2*(b:ℝ)*|(n:ℝ)*x-k| := by
  have d : (n:ℤ)*a-(b:ℤ)*k ≠ 0 := by
    intro h
    have g : (b:ℤ) ∣ n := cp.symm.dvd_of_dvd_mul_right ⟨k,sub_eq_zero.mp h⟩
    have w : b ∣ n := by exact_mod_cast g
    exact (not_le_of_gt (lt_of_le_of_lt hi big)) (Nat.le_of_dvd lo w)
  have dd : (1:ℝ) ≤ |(n:ℝ)*a-(b:ℝ)*k| := by
    have w : (1:ℤ) ≤ |(n:ℤ)*a-(b:ℤ)*k| := by
      have := abs_pos.mpr d
      omega
    exact_mod_cast w
  have e := abs_sub_le ((b:ℝ)*((n:ℝ)*x-k)) 0 ((n:ℝ)*(b*x-a))
  rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ b by positivity),
    abs_of_nonneg (show (0:ℝ) ≤ n by positivity)] at e
  rw [show (b:ℝ)*(n*x-k)-n*(b*x-a)=n*a-b*k by ring] at e
  have u := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ N by exact_mod_cast hi)
    (abs_nonneg ((b:ℝ)*x-a))
  linarith

/-- Degree surplus after paying for the possible close angle. -/
theorem large {P Q : ℤ} {n W : ℕ} {F D : ℝ}
    (hn : 30<n) (wd : 0<W) (pd : 0<D)
    (bound : F ≤ 2 * (n:ℝ)^(W-1) * (last P Q n:ℝ) * D)
    (surplus : 128 * B P Q ^ 4 * (n:ℝ)^W * D < F) :
    64 * B P Q ^ 4 < (payload P Q n:ℝ) := by
  have g := Nat.le_of_dvd (show 0<n by omega) (Nat.gcd_dvd_left n (last P Q n))
  have u : (last P Q n:ℝ) ≤ n * (payload P Q n:ℝ) := by
    exact_mod_cast (show last P Q n ≤ n * payload P Q n from
      le_trans (Audit27.split n (last P Q n)).le (Nat.mul_le_mul_right _ g))
  by_contra! sm
  have z := u.trans (mul_le_mul_of_nonneg_left sm (Nat.cast_nonneg n))
  have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z
    (show 0 ≤ 2 * (n:ℝ)^(W-1) by positivity)) pd.le
  apply (not_lt_of_ge (bound.trans a))
  convert surplus using 1
  rw [show W=(W-1)+1 by omega,pow_succ]
  simp only [Nat.add_sub_cancel]
  ring

#print axioms farey
#print axioms large
end Granville.Angle33
