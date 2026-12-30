import Mathlib.Tactic.Ring

namespace FirstPrimes.ThreeInversions

-- At y = -1/c the starting image r satisfies c*r = k*p-i.
-- The far endpoint is B = (p+D)/2. Only k = c/2 can cross it.
theorem midpoint (c r k p i B : ℤ) (hc : 0 < c) (hp : 0 < p)
    (repr : c*r = k*p-i)
    (left : -p < c*(2*B-p) + 2*i - 2*(c*i))
    (right : c*(2*B-p) + 2*i < p)
    (hit : r ≤ B ∧ B < r+i) : 2*k = c := by
  have hl := Int.mul_le_mul_of_nonneg_left hit.1 (le_of_lt hc)
  have hr := Int.mul_lt_mul_of_pos_left hit.2 hc
  have a : -p < (2*k-c)*p := by
    rw [Int.mul_add, repr] at hr
    rw [show (2*k-c)*p = 2*(k*p)-c*p by ring]
    rw [show c*(2*B-p) = 2*(c*B)-c*p by ring] at left
    omega
  have b : (2*k-c)*p < p := by
    rw [repr] at hl
    rw [show (2*k-c)*p = 2*(k*p)-c*p by ring]
    rw [show c*(2*B-p) = 2*(c*B)-c*p by ring] at right
    omega
  rcases lt_trichotomy (2*k) c with h | h | h
  · have := Int.mul_le_mul_of_nonneg_right (show 2*k-c ≤ -1 by omega) (le_of_lt hp)
    rw [neg_one_mul] at this
    omega
  · exact h
  · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ 2*k-c by omega) (le_of_lt hp)
    rw [one_mul] at this
    omega

#print axioms midpoint
end FirstPrimes.ThreeInversions
