import Mathlib.Tactic.Ring

namespace FirstPrimes.FoldedLifts

-- Common length d. x is already folded into [0,d].
def twice (d x : ℤ) := min (2*x) (2*d-2*x)

theorem doubleStep (d c x : ℤ)
    (skip : x ≠ c) (other : x ≠ d-c) :
    (x < c ↔ ((x < d-c) ↔ twice d x < twice d c)) := by
  unfold twice
  omega

-- The second strict test in the two-thirds case always uses 2z.
-- Include the tie as its own extra bit.
theorem twoThirds (b k : ℤ) (hb : 0 < b) (hk : 0 ≤ k)
    (avoid : 3*k ≠ b) :
    ((3*k < 2*b) ↔ 3*twice b k < 2*b) ↔
      ((3*(b-k) < 2*b) ↔ 3*k = 2*b) := by
  unfold twice
  omega

-- Substitution for a point on the boundary of the rational test.
theorem boundary (a b d M Z r y n sign : ℤ) (hb : 0 < b)
    (sub : d*y = b*n) :
    (sign*a*d*y + r*b*M ≤ b*d*Z ↔ sign*a*n ≤ d*Z-r*M) := by
  rw [show sign*a*d*y + r*b*M = b*(sign*a*n+r*M) by
        rw [show sign*a*d*y = sign*a*(d*y) by ring, sub]; ring,
      mul_assoc b d Z]
  constructor
  · intro h
    have := Int.le_of_mul_le_mul_left h hb
    omega
  · intro h
    exact Int.mul_le_mul_of_nonneg_left (by omega) (by omega)

#print axioms doubleStep
#print axioms twoThirds
#print axioms boundary
end FirstPrimes.FoldedLifts
