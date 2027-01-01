import Std
/-! Runge bound at index 11 for 2 ∥ P, Q = 3. -/
namespace Eleven

def cycl (b : Int) :=
  b^10 - 27*b^8 + 252*b^6 - 945*b^4 + 1215*b^2 - 243

def r (b : Int) := 8*b^5 - 108*b^3 + 279*b

theorem above (b : Int) : r b ^ 2 - 64*cycl b = 216*b^4+81*b^2+15552 := by
  unfold r cycl
  grind

theorem below (t : Int) : 64*cycl (t+10) - (r (t+10)-2)^2 =
    32*t^5+1384*t^4+22928*t^3+177359*t^2+605896*t+595504 := by
  unfold r cycl
  grind

theorem square (n : Int) : n^2 = n*n := by grind

theorem positive (b : Int) (hb : 10 ≤ b) : 2 < r b := by
  have q : r b = (8*b^2-108)*b^3+279*b := by unfold r; grind
  have h : 0 ≤ (8*b^2-108)*b^3 := by
    apply Int.mul_nonneg
    · have d := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ b by omega)
      rw [square]
      omega
    · exact Int.pow_nonneg (by omega)
  omega

theorem noSquare (b y : Int) (hb : 10 ≤ b) (h2 : b % 4 = 2)
    (hy : 0 ≤ y) : cycl b ≠ y^2 := by
  intro bad
  have rpos := positive b hb
  have upper : 64*cycl b < r b ^ 2 := by
    have t := above b
    have h4 := Int.pow_nonneg (m := 4) (show 0 ≤ b by omega)
    have hsq := Int.pow_nonneg (m := 2) (show 0 ≤ b by omega)
    omega
  have lower : (r b-2)^2 < 64*cycl b := by
    have t := below (b-10)
    rw [Int.sub_add_cancel] at t
    have h : 0 ≤ b-10 := by omega
    have h2' := Int.pow_nonneg (m := 2) h
    have h3 := Int.pow_nonneg (m := 3) h
    have h4 := Int.pow_nonneg (m := 4) h
    have h5 := Int.pow_nonneg (m := 5) h
    omega
  have sq : 64*cycl b = (8*y)^2 := by rw [bad]; grind
  rw [sq] at upper lower
  have hi : 8*y < r b := by
    apply Classical.byContradiction
    intro neg
    have h := Int.not_lt.mp neg
    have t := Int.mul_le_mul h h (by omega) (by omega)
    rw [square, square] at upper
    omega
  have lo : r b-2 < 8*y := by
    apply Classical.byContradiction
    intro neg
    have h := Int.not_lt.mp neg
    have t := Int.mul_le_mul h h (by omega) (by omega)
    rw [square, square] at lower
    omega
  unfold r at hi lo
  omega
end Eleven
#print axioms Eleven.noSquare
