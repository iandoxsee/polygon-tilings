import PadeHeight
import Mathlib.Algebra.Polynomial.Derivative

/-! A finite square-root approximation. This needs no analytic
or nonarchimedean convergence of the binomial expansion. -/
namespace FirstPrimes.PadeDet
open Polynomial Finset
noncomputable section

/-- The coefficient recurrence for G is a truncated differential equation. -/
theorem differential (N : ℕ) :
    X^N ∣ 2*((1-X)*derivative (G N)) - G N := by
  rw [X_pow_dvd_iff]
  intro i hi
  rw [sub_mul,one_mul,coeff_sub,coeff_ofNat_mul,coeff_sub,coeff_derivative]
  have aux : (X * derivative (G N)).coeff i = (G N).coeff i * (i:ℚ) := by
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_add,Nat.cast_one]
  rw [aux,G,cut_coeff,cut_coeff,if_pos (show i+1 ≤ N from hi),if_pos hi.le,c_succ]
  ring

theorem derivative_square (N : ℕ) : X^N ∣ derivative ((1-X)*(G N)^2) := by
  have eq : derivative ((1-X)*(G N)^2) =
      G N * (2*((1-X)*derivative (G N)) - G N) := by
    rw [pow_two,derivative_mul,derivative_mul,derivative_sub,derivative_X,derivative_one]
    ring
  rw [eq]
  exact dvd_mul_of_dvd_right (differential N) _

theorem square_coeff (N k : ℕ) (hk : k ≤ N) : ((G N)^2).coeff k = 1 := by
  induction k with
  | zero =>
    have g : (G N).eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero,G,cut_coeff,if_pos (Nat.zero_le _),c]
      simp
    rw [coeff_zero_eq_eval_zero,eval_pow,g,one_pow]
  | succ k ih =>
    have h := X_pow_dvd_iff.mp (derivative_square N) k hk
    rw [coeff_derivative,sub_mul,one_mul,coeff_sub,coeff_X_mul,ih (by omega)] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by positivity))

def geometric (N : ℕ) : ℚ[X] := ∑ j ∈ range (N+1), X^j

theorem square_remainder (N : ℕ) : X^(N+1) ∣ (G N)^2 - geometric N := by
  rw [X_pow_dvd_iff]
  intro k hk
  rw [coeff_sub,square_coeff _ _ (by omega),geometric,finset_sum_coeff]
  simp [coeff_X_pow, hk]

theorem error_order (a b N t : ℕ) (hab : b ≤ a) (ht : t ≤ a+b+1) (hN : t ≤ N+1) :
    X^t ∣ A a b - B a b * G N := by
  rw [X_pow_dvd_iff]
  intro i hi
  exact matched a b N hab i (by omega) (by omega)

end
end FirstPrimes.PadeDet
#print axioms FirstPrimes.PadeDet.differential
#print axioms FirstPrimes.PadeDet.square_remainder
