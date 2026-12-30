import Mathlib.Tactic.Ring

namespace FirstPrimes.AdjacentCounts

-- Adjacent reciprocal phases in one fraction.
theorem phase (a b s : ℤ) :
    a * (s - 1) + b*s = (a+b)*(s-1)+b := by ring

-- Moving a threshold to the preceding multiple of the modulus.
theorem move (h p j n y : ℤ) (hh : 0 < h) (hj : 0 < j)
    (small : j < h) (cut : j*(p-1) = h*n) :
    (j*p < h*y ↔ n < y) := by
  have k : j*p = h*n+j := by rw [←cut];ring
  constructor
  · intro hy
    exact Int.lt_of_mul_lt_mul_left (by omega : h*n < h*y) hh.le
  · intro hy
    have t := Int.mul_le_mul_of_nonneg_left (show n+1 ≤ y by omega) hh.le
    rw [Int.mul_add,Int.mul_one] at t
    omega

#print axioms phase
#print axioms move

end FirstPrimes.AdjacentCounts
