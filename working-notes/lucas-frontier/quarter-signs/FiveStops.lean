import TraceScreen
import PowerDescent
namespace Granville.OrbitDescent
open LayerPrimitive TraceScreen

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fiveScreens :
    passed 163 14 75 5 35 50 98 = true ∧
    passed 277 12 10 5 254 194 111 = true ∧
    passed 349 3 5 174 233 70 347 = true ∧
    passed 397 34 5 73 362 159 310 = true ∧
    passed 491 225 2 1 467 246 1 = true := by
  decide +kernel

/-- The base assertion for all coefficients suffices for all powers. -/
theorem liftAll {p : ℕ} (gt : 1 < p)
    (base : ∀ A B, Admissible A B → HasWitness A B p ∧ HasWitness A B (2*p))
    {P Q : ℤ} (hp : Admissible P Q) (a b : ℕ) :
    HasWitness P Q (2^a * p^(b+1)) := by
  have bp : 0 < p^b := pow_pos (by omega) _
  cases a with
  | zero =>
    rw [pow_zero,one_mul,pow_succ,powerOdd hp bp gt (fun _ pr h => pr.dvd_of_dvd_pow h)]
    exact (base _ _ (powerPair hp bp).1).1
  | succ a =>
    have pos : 0 < 2^a*p^b := by positivity
    have supp (l : ℕ) (pr : Nat.Prime l) (dvd : l ∣ 2^a*p^b) : l ∣ 2*p := by
      rcases pr.dvd_mul.mp dvd with x|x
      · exact dvd_mul_of_dvd_left (pr.dvd_of_dvd_pow x) _
      · exact dvd_mul_of_dvd_right (pr.dvd_of_dvd_pow x) _
    rw [show 2^(a+1)*p^(b+1) = 2^a*p^b*(2*p) by ring, powerOdd hp pos (by omega) supp]
    exact (base _ _ (powerPair hp pos).1).2

#print axioms fiveScreens
#print axioms liftAll
end Granville.OrbitDescent
