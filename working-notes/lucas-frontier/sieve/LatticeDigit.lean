import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! The characteristic-vector calculation of lattice-digit.md.
The signature congruence is an input. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.LatticeDigit
open Finset

section Integral
variable {A : Type*} [CommRing A]

theorem half_square {i : A} (hi : i^2 = -1) (u v : A) :
    ((1+i)*u + 2*v)^2 = 2 * (i*u^2 + 2*((1+i)*u*v + v^2)) := by
  linear_combination u^2 * hi

private theorem four (f : A →+ ZMod 8) (a : A) : f (4*a) = 4*f a := by
  simpa only [Nat.cast_ofNat, nsmul_eq_mul] using map_nsmul f 4 a

private theorem eight (f : A →+ ZMod 8) (a : A) : f (8*a) = 0 := by
  have h : f (8*a) = 8*f a := by
    simpa only [Nat.cast_ofNat, nsmul_eq_mul] using map_nsmul f 8 a
  rw [h, show (8 : ZMod 8) = 0 from rfl, zero_mul]

/-- The norm difference modulo 8 has a well-defined top bit. -/
theorem top_bit {i y u v x : A} (hi : i^2 = -1) (hy : y = (1+i)*u + 2*v)
    (f : A →+ ZMod 8) (hsig : f (2*x*y^2) = 0) :
    (ZMod.castHom (show 2 ∣ 8 by decide) (ZMod 2)) (f (x*i*u^2)) = 0 := by
  rw [hy, half_square hi,
    show 2*x*(2*(i*u^2 + 2*((1+i)*u*v + v^2))) =
      4*(x*i*u^2) + 8*(x*((1+i)*u*v + v^2)) by ring,
    map_add, four, eight, add_zero] at hsig
  exact (show ∀ z : ZMod 8, 4*z = 0 →
    (ZMod.castHom (show 2 ∣ 8 by decide) (ZMod 2)) z = 0 by decide) _ hsig

end Integral

section Cyclic
variable {k R : Type*} [CommRing k] [CommRing R] [CharP R 2]

/-- Testing against all multiples of a monomial determines the coefficient. -/
theorem adjoint (tr : k →+ ZMod 2)
    (perfect : ∀ a, (∀ b, tr (a*b) = 0) → a = 0)
    (frob : ∀ a, tr (a^2) = tr a) (surj : ∀ b : k, ∃ a, a^2 = b) {z w : k}
    (test : ∀ b, tr (z*b) = tr (w*b^2)) : z^2 = w := by
  apply sub_eq_zero.mp
  apply perfect
  intro b
  obtain ⟨a,rfl⟩ := surj b
  rw [sub_mul, ← mul_pow, map_sub, frob, test, sub_self]

theorem square_sum (s : Finset ℕ) (f : ℕ → R) :
    (∑ j ∈ s, f j)^2 = ∑ j ∈ s, (f j)^2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, add_sq, ih, show (2:R) = 0 by
      simpa using CharP.cast_eq_zero R 2, zero_mul, zero_mul, add_zero]

/-- The cyclic coefficient at j and the one at j+b agree. Squaring
one half of the vector extracts the even part of the weight. -/
theorem decompose (f : k →+* R) (S : R) (b : ℕ) (z w : ℕ → k)
    (period : ∀ j < b, z (b+j) = z j)
    (even : ∀ j < b, (z j)^2 = w (2*j)) :
    ∃ u : R, (∑ j ∈ range (b+b), f (z j)*S^j) = (1+S^b)*u ∧
      u^2 = ∑ j ∈ range b, f (w (2*j))*S^(2*j) := by
  refine ⟨∑ j ∈ range b, f (z j)*S^j, ?_, ?_⟩
  · rw [sum_range_add, add_mul, one_mul, mul_sum]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [period j (mem_range.mp hj), pow_add]
    ring
  · rw [square_sum]
    apply sum_congr rfl
    intro j hj
    rw [← even j (mem_range.mp hj), map_pow, mul_pow, mul_comm 2 j, pow_mul]

/-- The logarithmic derivative computation uses only the Leibniz rule. -/
structure Euler (R : Type*) [CommRing R] where
  d : R →+ R
  prod : ∀ x y, d (x*y) = d x*y + x*d y

variable (D : Euler R)

theorem Euler.square (a : R) : D.d (a^2) = 0 := by
  rw [sq, D.prod, mul_comm a, CharTwo.add_self_eq_zero]

theorem Euler.even_odd (S a b : R) (hs : D.d S = S) :
    (a^2+S*b^2)+D.d (a^2+S*b^2) = a^2 := by
  rw [map_add, D.prod, D.square, D.square, hs, mul_zero, add_zero, zero_add,
    add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- If two weights produce zero bits, the unknown weight cancels.
The factor m permits either convention for the dual vector. -/
theorem cancel (L : R →+ ZMod 2) {W V m x i u v g : R}
    (hw : IsUnit W) (hv : IsUnit V)
    (hu : (W*u)^2 = W*m + D.d (W*m))
    (hv' : (W*V*v)^2 = W*V*m + D.d (W*V*m))
    (hg : D.d V = V*g)
    (h₁ : L (W*(x*i*u^2)) = 0)
    (h₂ : L (W*V*(x*i*v^2)) = 0) :
    L (x*i*m*g) = 0 := by
  have eq : W*(x*i*u^2) + W*V*(x*i*v^2) = x*i*m*g := by
    apply (hw.mul hv).mul_right_inj.mp
    rw [show W*V*m = W*m*V by ring, D.prod, hg] at hv'
    linear_combination x*i*V*hu + x*i*hv' +
      x*i*V*(CharTwo.add_self_eq_zero (W*m+D.d (W*m)))
  rw [← eq, map_add, h₁, h₂, add_zero]

theorem Euler.one : D.d 1 = 0 := by simpa using D.square 1

/-- Quotient of binomials with prefactor p of logarithmic derivative r.
For the main unit r = 0. For the alternate test r = 1. -/
theorem logarithm {a b p r V y z : R}
    (hb : IsUnit (1+b)) (ha : D.d a = a) (hb' : D.d b = b)
    (hp : D.d p = p*r) (hv : V*(1+b) = p*(1+a))
    (hy : (1+a)*y = a) (hz : (1+b)*z = b) :
    D.d V = V*(r+y+z) := by
  have hd := congrArg D.d hv
  rw [D.prod, D.prod, map_add, map_add, D.one, zero_add, zero_add, ha, hb', hp] at hd
  apply hb.mul_left_inj.mp
  linear_combination hd - (r+y)*hv - p*hy - V*hz - V*(CharTwo.add_self_eq_zero b)

end Cyclic
end FirstPrimes.LatticeDigit

#print axioms FirstPrimes.LatticeDigit.top_bit
#print axioms FirstPrimes.LatticeDigit.adjoint
#print axioms FirstPrimes.LatticeDigit.decompose
#print axioms FirstPrimes.LatticeDigit.cancel
#print axioms FirstPrimes.LatticeDigit.logarithm
