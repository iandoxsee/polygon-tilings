import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FirstPrimes.AnchorArithmetic

-- A root of X²+X+1 cannot be a ratio of two small integers.
theorem cubic (q A B H z : ℤ) (bound : 3*H^2 < q)
    (smallA : -H ≤ A ∧ A ≤ H) (smallB : -H ≤ B ∧ B ≤ H)
    (nz : B ≠ 0) (root : q ∣ z^2+z+1) : ¬ q ∣ A-z*B := by
  intro ratio
  have div : q ∣ A^2+A*B+B^2 := by
    rw [show A^2+A*B+B^2 = (A-z*B)*(A+z*B+B)+(z^2+z+1)*B^2 by ring]
    exact Int.dvd_add (dvd_mul_of_dvd_left ratio _) (dvd_mul_of_dvd_left root _)
  have pos : 0 < A^2+A*B+B^2 := by
    have bp : 0 < B^2 := by
      rcases lt_or_gt_of_ne nz with h | h <;> nlinarith
    nlinarith [sq_nonneg (A+B), sq_nonneg A]
  have a2 : A^2 ≤ H^2 := by nlinarith
  have b2 : B^2 ≤ H^2 := by nlinarith
  nlinarith [Int.le_of_dvd pos div, sq_nonneg (A-B)]

-- Exact endpoint of the congruence class in the short-anchor argument.
theorem cutoff (u k r d D i : ℕ) (lo : u*(k*d+r) < D)
    (hi : D < u*(k*d+r+d)) :
    u*(r+i*d) ≤ D ↔ i ≤ k := by
  constructor
  · intro h
    by_contra hn
    have g := Nat.mul_le_mul_right d (show k+1 ≤ i by omega)
    rw [Nat.add_mul, one_mul] at g
    have := Nat.mul_le_mul_left u (show k*d+r+d ≤ r+i*d by omega)
    omega
  · intro h
    have g := Nat.mul_le_mul_right d h
    have := Nat.mul_le_mul_left u (show r+i*d ≤ k*d+r by omega)
    omega

#print axioms cubic
#print axioms cutoff
end FirstPrimes.AnchorArithmetic
