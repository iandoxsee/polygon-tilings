import Mathlib.Tactic.Ring

namespace FirstPrimes.EvenCollision

variable {R : Type*} [CommRing R]

-- Convolution in the group ring. Primes mark the starred arguments.
theorem fixed (U V : R) (sq : U*U=1) :
    U*((1+U)*V)=(1+U)*V := by
  rw [←mul_assoc, mul_add, mul_one, sq, add_comm U]

theorem complete (U S E E' C C' : R) (sq : U*U=1)
    (orth : S*((1+U)*(E'+C')) = 0) :
    U*((1+U)*(E+C))*E' + (1+U)*S*E' +
      (1+U)*(C'*(E+S)+C'*C) =
      (1+U)*(E+C)*(E'+C') := by
  rw [fixed U (E+C) sq]
  calc
    _ = (1+U)*(E+C)*(E'+C') + S*((1+U)*(E'+C')) := by ring
    _ = _ := by rw [orth, add_zero]

theorem signed (t y a : ℤ)
    (avoid : a ≠ y) (opp : t-a ≠ y) :
    ((a < y) ↔ ¬(t-a < y)) ↔ min a (t-a) < min y (t-y) := by
  omega

#print axioms fixed
#print axioms complete
#print axioms signed
end FirstPrimes.EvenCollision
