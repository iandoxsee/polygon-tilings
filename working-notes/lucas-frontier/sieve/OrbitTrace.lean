import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.ArithmeticFunction

/-! Binary arithmetic in the orbit and reflection arguments.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.OrbitTrace

variable {B : Type*} [CommRing B]

/-- Linear normalization of the shallow slope on all components at once. -/
theorem normalize (S b w : B) (hb : b^2 + b = S) (hw : (1+b)*w = 1) :
    S^2 * w^2 = b^2 := by
  rw [← mul_pow, ← hb, show (b^2 + b)*w = b*((1+b)*w) by ring, hw, mul_one]

theorem changeSlope (two : ∀ a : B, a+a=0) (b e t : B) (he : e^2 = e) :
    (b+e)^2*t^2 = b^2*t^2 + e*t^2 := by
  have h : (b+e)^2 = b^2 + e^2 := by
    calc
      _ = b^2 + e^2 + (b*e + b*e) := by ring
      _ = _ := by rw [two, add_zero]
  rw [h, he, add_mul]

/-- A change of center column has a corresponding solution of each
Kummer equation, using the appropriate pair sum a. -/
theorem liftColumn (a S t e : B) (he : e^2 = e) (ht : S*t=1) :
    (e*(a*t))^2 + e*(a*t) = a*(S+a)*(e*t^2) := by
  rw [mul_pow, he]
  calc
    _ = e*(a*t)^2 + e*(a*t)*(S*t) := by rw [ht, mul_one]
    _ = _ := by ring

theorem forced {V : Type*} [AddCommGroup V] (x : V) (s : Finset ℕ)
    (T : ℕ → V →+ V) (a b : V →+ V)
    (relation : ∀ v, a v - b v = ∑ i ∈ s, T i v)
    (kill : ∀ i ∈ s, T i x = 0) : a x = b x := by
  apply sub_eq_zero.mp
  rw [relation, Finset.sum_eq_zero kill]

def E (C H : ℤ → B) (j : ℤ) := C (j-1) + C (j-2) + H j

theorem reflectionStep (two : ∀ a : B, a+a=0)
    (C H : ℤ → B) (symm : ∀ j, C (-j) = C j)
    (k : ℤ) (p : B) :
    (C (k-1) + C (k+1) + p) +
    (C k + C (k+2) + (p + H (-k) + H (k+1))) =
    E C H (-k) + E C H (k+1) := by
  unfold E
  rw [show -k-1 = -(k+1) by ring, show -k-2 = -(k+2) by ring,
    symm, symm, show k+1-1=k by ring, show k+1-2=k-1 by ring]
  conv => rhs; rw [← add_zero (_ + _), ← two p]
  ring

#print axioms normalize
#print axioms changeSlope
#print axioms liftColumn
#print axioms forced
#print axioms reflectionStep
end FirstPrimes.OrbitTrace
