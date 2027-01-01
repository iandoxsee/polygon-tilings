import Std

/-!
Algebra in the real quarter pairing. Inputs are named inverses to avoid
division by nonunits in reductions. The results apply in commutative rings.
-/
open Lean.Grind
namespace QuarterPairing
variable {K : Type} [CommRing K]

/-- If u is the inverse of z, the real factor is a square times u. -/
theorem factor (z u : K) (hz : z*u = 1) :
    2 + (z+u) = u*(1+z)^2 := by grind

/-- Cross multiplication of the square-ratio identity, with h² = z'/z. -/
theorem squareRatio (z u z' u' h : K)
    (hz : z*u = 1) (hz' : z'*u' = 1) (hh : h^2*z = z') :
    (2+(z'+u')) * (h*(1+z))^2 =
    (2+(z+u)) * (1+z')^2 := by
  have he : u'*h^2 = u := by
    calc
      _ = u'*h^2*(z*u) := by rw [hz]; grind
      _ = u'*(h^2*z)*u := by grind
      _ = u := by rw [hh]; grind
  rw [factor z u hz, factor z' u' hz']
  grind

/-- The square root of the ratio is real. Here ih is the inverse of h. -/
theorem realRatio (z u z' u' h ih : K)
    (hz : z*u = 1) (hz' : z'*u' = 1) (hh : h^2*z = z') (hi : h*ih = 1) :
    h*(1+z)*(1+u') = ih*(1+u)*(1+z') := by
  have he : h*u' = ih*u := by
    calc
      _ = (h*u')*(z*u)*(h*ih) := by rw [hz, hi]; grind
      _ = ih*u*(h^2*z)*u' := by grind
      _ = ih*u := by rw [hh]; grind
  calc
    _ = h*u'*(1+z)*(1+z') := by grind
    _ = ih*u*(1+z)*(1+z') := by rw [he]
    _ = _ := by grind

/-- With r=1/T and C=4c the normalized factor Y differs
from the relative norm by four times the explicit error below. -/
theorem dyadicError (z u r c : K) (hz : z*u = 1) (ht : (z+u)*r = 1) :
    (2+(z+u))*(4*c+(z+u))*r^2 =
      (1+2*z*r^2)*(1+2*u*r^2) + 4*(c*r*(1+2*r)-r^4) := by
  have h1 : (2+(z+u))*r = 1+2*r := by grind
  have h2 : (4*c+(z+u))*r = 1+4*c*r := by grind
  calc
    _ = ((2+(z+u))*r)*((4*c+(z+u))*r) := by grind
    _ = _ := by rw [h1,h2]; grind

/-- C = 2c includes valuations 3/2 and 1. -/
theorem dyadicGeneral (z u r c : K) (hz : z*u = 1) (ht : (z+u)*r = 1) :
    (2+(z+u))*(2*c+(z+u))*r^2 =
      (1+2*(1+c)*z*r^2)*(1+2*(1+c)*u*r^2) +
        4*(c*r^2-(1+c)^2*r^4) := by
  have h1 : (2+(z+u))*r = 1+2*r := by grind
  have h2 : (2*c+(z+u))*r = 1+2*c*r := by grind
  calc
    _ = ((2+(z+u))*r)*((2*c+(z+u))*r) := by grind
    _ = _ := by rw [h1,h2]; grind

/-- The dyadic input to the bit computation, cleared of denominators. -/
theorem bitInput (z u r : K) (hz : z*u = 1) (ht : (z+u)*r = 1)
    (htwo : (2 : K) = 0) : (1+z^4)*(z*r^2) = z^3 := by
  have h : 1+z^4 = ((z+u)*z)^2 := by grind
  rw [h]
  calc
    _ = ((z+u)*r)^2*z^3 := by grind
    _ = z^3 := by rw [ht]; grind

#print axioms squareRatio
#print axioms realRatio
#print axioms dyadicError
#print axioms dyadicGeneral
#print axioms bitInput
end QuarterPairing
