import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Ring

namespace Granville.Lehmer32

variable {R : Type*} [CommRing R]

def lucas (P Q : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | n+2 => P * lucas P Q (n+1) - Q * lucas P Q n

/-- The pair contains the normalized terms of indices 2m+1, 2m+2. -/
def lehmer (A B : R) : ℕ → R × R
  | 0 => (1,1)
  | m+1 =>
    let (x,y) := lehmer A B m
    (A*y-B*x, (A*y-B*x)-B*y)

/-- Covers irrational P and real or complex rescalings without division. -/
theorem transport (P Q A B t : R) (ha : P^2=t*A) (hb : Q=t*B) (m : ℕ) :
    lucas P Q (2*m+1) = t^m * (lehmer A B m).1 ∧
    lucas P Q (2*m+2) = P*t^m * (lehmer A B m).2 := by
  induction m with
  | zero => simp [lucas,lehmer]
  | succ m ih =>
    rw [Nat.mul_succ,lehmer]
    have step : lucas P Q (2*m+2+1) =
        t^(m+1) * (A*(lehmer A B m).2 - B*(lehmer A B m).1) := by
      rw [lucas,ih.2,ih.1,hb]
      rw [show P*(P*t^m*(lehmer A B m).2) = P^2*t^m*(lehmer A B m).2 by ring, ha]
      ring
    refine ⟨step,?_⟩
    rw [lucas,step,ih.2,hb]
    ring

#print axioms transport
end Granville.Lehmer32
