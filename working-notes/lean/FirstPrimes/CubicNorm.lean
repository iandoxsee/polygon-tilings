import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! The two residue fields at 5 in the 21 and 42 proof. A proof of the
finite norm obstruction on homogeneous inputs, including the pole case.
The link to reduction of the number field remains on paper. -/

namespace FirstPrimes.Paired

abbrev F := ZMod 5

/-- Norm of s+tY when Y^3+aY^2+bY+c=0. -/
def norm3 (a b c s t : F) := s^3-a*s^2*t+b*s*t^2-c*t^3

/-- Determinant of the multiplication matrix in order 1,Y,Y². -/
theorem norm_det (a b c s t : F) :
    s * (s*(s-a*t) + b*t^2) - c*t*(t*t) = norm3 a b c s t := by
  unfold norm3
  ring

/-- For sign d the norm of w*(C+P^2/(2+dY)), multiplied by
the square of the denominator norm. This also works when P is zero mod 5. -/
def side (a b c w d P C : F) :=
  w^3 * norm3 a b c 2 d * norm3 a b c (2*C+P^2) (d*C)

theorem nonsquare_pair (d P C : F) (hd : d=1 ∨ d= -1) (h : P ≠ 0 ∨ C ≠ 0) :
    (∀ z : F, side 0 4 2 4 d P C ≠ z^2) ∨
    (∀ z : F, side 4 0 3 3 d P C ≠ z^2) := by
  rcases hd with rfl|rfl <;> revert P C <;> decide

end FirstPrimes.Paired
