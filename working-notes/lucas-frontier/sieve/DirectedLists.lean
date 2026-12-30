import Mathlib.Tactic.Ring

namespace FirstPrimes.DirectedLists

-- Unfold an odd representative into the two multiples that bound its distance.
theorem crossing (s y k p : ℤ) :
    (-(y) < (2*s-1)*y-2*k*p ∧ (2*s-1)*y-2*k*p < y) ↔
    ((s-1)*y < k*p ∧ k*p < s*y) := by
  rw [show 2*k*p = 2*(k*p) by ring, show (2*s-1)*y = 2*(s*y)-y by ring, show (s-1)*y = s*y-y by ring]
  omega

-- Before the second crossing, only the multiple k=1 can occur.
theorem firstWave (s y k p : ℤ) (hp : 0 < p) (hl : 0 ≤ (s-1)*y)
    (hu : s*y < 2*p)
    (hit : -(y) < (2*s-1)*y-2*k*p ∧ (2*s-1)*y-2*k*p < y) : k = 1 := by
  rw [crossing] at hit
  rcases lt_trichotomy k 1 with h|h|h
  · have hk := Int.mul_le_mul_of_nonneg_right (show k ≤ 0 by omega) (le_of_lt hp)
    rw [zero_mul] at hk
    omega
  · exact h
  · have hk := Int.mul_le_mul_of_nonneg_right (show 2 ≤ k by omega) (le_of_lt hp)
    omega

#print axioms crossing
#print axioms firstWave
end FirstPrimes.DirectedLists
