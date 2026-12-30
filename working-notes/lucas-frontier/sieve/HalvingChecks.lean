import UniformDescent
import Mathlib.Tactic.NormNum

namespace FirstPrimes.BinarySync

/-- Global chord-and-tangent calculation. If T has coordinates
(U²,-UVZ), the line meets the cubic again at the double root (U+V)(U+Z).
The identity allows the third intersection to coincide with that root. -/
theorem half_line {K : Type*} [CommRing K] (U V Z s : K) :
    s * (s-(U^2-V^2)) * (s-(U^2-Z^2)) -
        (U*V*Z - (U+V+Z)*(s-U^2))^2 =
      (s-U^2) * (s-(U+V)*(U+Z))^2 := by ring

theorem half_coordinates {K : Type*} [CommRing K] (U V Z : K) :
    let X := (U+V)*(U+Z)
    let Y := U*V*Z-(U+V+Z)*(X-U^2)
    X-(U^2-V^2) = (U+V)*(V+Z) ∧
    X-(U^2-Z^2) = (U+Z)*(V+Z) ∧
    Y = -(U+V)*(U+Z)*(V+Z) ∧
    Y^2 = X*(X-(U^2-V^2))*(X-(U^2-Z^2)) := by
  intro X Y
  refine ⟨by unfold X; ring,by unfold X; ring,by unfold Y X; ring,?_⟩
  have h := half_line U V Z X
  rw [show X-(U+V)*(U+Z)=0 from sub_self X, zero_pow (by decide : 2 ≠ 0), mul_zero] at h
  exact (sub_eq_zero.mp h).symm

/-- Division-free form of the change of shallow scaling. -/
theorem shallow_scale {B : Type*} [CommRing B] {I b S r : B}
    (h : AS b = S) (hI : AS I * S^2 = r) :
    AS I * b^2 * (1-b)^2 = r := by
  rw [← hI, ← h]
  unfold AS
  ring

-- Depth 2 with aligned roots 1,−7,9 gives the depth-one abscissa −15.
example : Roots (-3 : ℤ) (-5) 1 1 1 (-7) 9 := by norm_num [Roots]
example : Scaled (-3 : ℤ) (-5) 0 (-15) := by
  exact ⟨-15,by norm_num⟩

#print axioms half_line
#print axioms half_coordinates
#print axioms digitMap
#print axioms synchronize
#print axioms shallow
#print axioms shallow_scale
#print axioms rigid_of_rank
#print axioms ratio_equation
#print axioms integral_step
#print axioms squares_mod_four
#print axioms to_depth_one
#print axioms uniform_of_rank
#check @synchronize
#check @shallow
#check @uniform_of_rank
#print Arithmetic

end FirstPrimes.BinarySync
