import Isolate34

namespace Granville.Balance35

def P (x y : ℤ) := x^2 - 16*y^2
def q (x y : ℤ) := y*(29*x+270*y)

/-- The six factorizations are identities in the same two variables. -/
theorem six (x y : ℤ) :
    let a := P x y
    let b := q x y
    b^2 = y^2*(29*x+270*y)^2 ∧
    a^2 = (x-4*y)^2*(x+4*y)^2 ∧
    a^2-b^2 = (a-b)*(a+b) ∧
    a^2-2*b^2 = ((x-18*y)^2-968*y^2)*((x+18*y)^2-98*y^2) ∧
    a^2-3*b^2 = ((x-10*y)^2-2352*y^2)*((x+10*y)^2-3*y^2) ∧
    a^2-4*b^2 = (a-2*b)*(a+2*b) := by
  dsimp [P,q]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Use v = x+270*u to make the two factors of q independent. -/
theorem four (u v : ℤ) : q (v-270*u) (29*u) = 29^2*u*v := by
  unfold q
  ring

theorem away (x y : ℤ) (hy : 90*y ≤ x) (pos : 0 < y) :
    2*q x y < P x y ∧ 0 < q x y := by
  unfold P q
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hy pos.le,
    mul_nonneg (show 0 ≤ x-90*y by linarith) (show 0 ≤ x+32*y by linarith)]

/-- Common divisors of two affine forms divide their fixed determinant. -/
theorem determinant {a b c d t m : ℤ} (h : m ∣ a*t+b) (g : m ∣ c*t+d) :
    m ∣ a*d-c*b := by
  rw [show a*d-c*b=a*(c*t+d)-c*(a*t+b) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right g _) (dvd_mul_of_dvd_right h _)

/-- Pullback through P/q. A critical value must have small degree. -/
theorem critical {K : Type*} [Field K] {x s : K}
    (sol : x^2-16=s*(29*x+270)) (crit : 2*x-29*s=0) :
    841*s^2+1080*s+64=0 := by
  linear_combination (2*x-29*s)*crit - 4*sol

theorem separated {K : Type*} [Field K] {x s : K}
    (sol : x^2-16=s*(29*x+270)) (crit : 2*x-29*s=0) :
    (841*s^2+64)^2-1080^2*s^2=0 := by
  linear_combination (841*s^2+64-1080*s)*(critical sol crit)

/-- Near any real target one can use a single positive-modulus CRT class.
The integer representative is chosen here just below an integer target. -/
theorem imitate (target residue : ℤ) {m : ℤ} (pos : 0 < m) :
    ∃ y : ℤ, m ∣ y-residue ∧ 0 ≤ target-y ∧ target-y < m := by
  refine ⟨target-(target-residue)%m,?_,?_,?_⟩
  · refine ⟨(target-residue)/m, ?_⟩
    linarith [Int.emod_add_mul_ediv (target-residue) m]
  · linarith [Int.emod_nonneg (target-residue) pos.ne']
  · linarith [Int.emod_lt_of_pos (target-residue) pos]

/-- A short root modulo a modulus exceeding the layer and the square
is exactly a square. This implication can be used in either direction. -/
theorem exactRoot {F m y : ℤ} (hF : 0 ≤ F) (small : F < m) (sy : y^2 < m)
    (cong : m ∣ F-y^2) : F=y^2 := by
  by_contra h
  have l := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr h)) (Repeat34.toAbs cong)
  have z : |F-y^2| < m := abs_lt.mpr ⟨by linarith,by nlinarith⟩
  exact z.not_ge l

#print axioms six
#print axioms four
#print axioms away
#print axioms determinant
#print axioms critical
#print axioms separated
#print axioms imitate
#print axioms exactRoot
end Granville.Balance35
