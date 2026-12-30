import Mathlib.Tactic.Ring

namespace FirstPrimes.DirectedInverse

-- If y is nonzero and t is different from both zero and one modulo a
-- prime, then z = ty mod p is nonzero and differs from y.
theorem splitResidue (p y t : ℤ) (hy : 0 < y) (hp : y < p)
    (nz : 0 < t*y % p) (ne : t*y % p ≠ y) :
    (t*y % p < y) ↔ ((1-t)*y % p < y) := by
  have h := Int.emod_lt_of_pos (t*y) (show 0 < p by omega)
  have e : (1-t)*y % p = (y - t*y % p) % p := by
    rw [show (1-t)*y = y-t*y by ring, Int.sub_emod, Int.sub_emod y (t*y % p), Int.emod_emod]
  rw [e]
  by_cases h₁ : t*y % p < y
  · rw [Int.emod_eq_of_lt (show 0 ≤ y-t*y%p by omega)
        (show y-t*y%p < p by omega)]
    omega
  · have h₂ : (y - t*y % p) % p = (y - t*y % p + p) % p := by
      rw [Int.add_emod_right]
    rw [h₂, Int.emod_eq_of_lt (show 0 ≤ y-t*y%p+p by omega)
        (show y-t*y%p+p < p by omega)]
    omega

#print axioms splitResidue
end FirstPrimes.DirectedInverse
