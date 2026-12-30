import Mathlib.Tactic.NormNum
import ConjugateCover
import LogSaturation
import NonunitHalf

open FirstPrimes.FourConjugates FirstPrimes.LogSaturation FirstPrimes.DyadicHalf
#print axioms trace_classes
#print axioms FirstPrimes.FourConjugates.normalize
#print axioms four_to_cubic
#print axioms conjugate_cover
#print axioms separate_roots
#print axioms ordinate_iff
#print axioms linear_center
#print axioms reduce_fraction_span
#print axioms lift_independent
#print axioms global_span
#print axioms exclude_secant
#print axioms exclude_affine
#print axioms half_identity
#print axioms digit_half
#print axioms digit_complement
#print axioms digit_product
#print axioms digit_one_sub_four
#print axioms digit_even_half
#check @digit_even_half
#check @conjugate_cover
#check @exclude_secant
#check @exclude_affine
#check @digit_half

-- Explicit smooth example with common ramified class 1, exponent one, and a negative sign.
-- At t=3, a=1, b=-2, d=-7, f=-14 the four twists give nonzero ordinate.
example : Branch (-1 : ℚ) 3 (-1) 1 2 1 := ⟨1, by norm_num⟩
example : Branch (-1 : ℚ) 3 (-1) (-2) 5 1 := ⟨1/2, by norm_num⟩
example : Branch (-1 : ℚ) 3 (-1) (-7) 10 1 := ⟨1/3, by norm_num⟩
example : Branch (-1 : ℚ) 3 (-1) (-14) 17 1 := ⟨1/4, by norm_num⟩

example : Y (1700 : ℚ) 1 (-2) (-7) (-14) 3 1700 ^ 2 =
    cubic 1700 1 (-2) (-7) (-14) (X 1700 1 (-2) (-7) (-14) 3) := by
  apply quartic_to_cubic <;> norm_num

-- The pole cannot be silently included. Totalized division collapses both sides.
example : Y (1700 : ℚ) 1 (-2) (-7) (-14) (-14) 1 ^ 2 =
    cubic 1700 1 (-2) (-7) (-14) (X 1700 1 (-2) (-7) (-14) (-14)) ∧
    (1 : ℚ)^2 ≠ 1700*(-14-1)*(-14-(-2))*(-14-(-7))*(-14-(-14)) := by
  norm_num [X, Y, cubic]
