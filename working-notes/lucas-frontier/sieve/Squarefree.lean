import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

namespace FirstPrimes.SquarefreeSign

open NumberTheorySymbols

theorem square_mod_four (z : ℤ) : z^2 % 4 = 0 ∨ z^2 % 4 = 1 := by
  rw [pow_two, Int.mul_emod]
  have hz : 0 ≤ z%4 := Int.emod_nonneg _ (by decide)
  have hz' : z%4 < 4 := Int.emod_lt_of_pos _ (by decide)
  interval_cases z%4 <;> decide

theorem obstruction {A z : ℤ} {D d : ℕ}
    (hd : D % 4 = 3) (ha : A % 4 = 3)
    (hJ : J(A | D) = 1)
    (fac : A = (d:ℤ)*z^2 ∨ A = -((d:ℤ)*z^2)) :
    J(D | d) = -1 := by
  have oddD : Odd D := Nat.odd_iff.mpr (by omega)
  have hz : J(z | D)^2 = 0 ∨ J(z | D)^2 = 1 := by
    rcases jacobiSym.trichotomy z D with h|h|h <;> rw [h] <;> norm_num
  rcases fac with e|e
  · rw [e, Int.mul_emod] at ha
    have dm : d % 4 = 3 := by
      rcases square_mod_four z with m|m <;> rw [m] at ha <;> simp at ha; omega
    rw [e, jacobiSym.mul_left, jacobiSym.pow_left,
        jacobiSym.quadratic_reciprocity_three_mod_four dm hd] at hJ
    rcases hz with h|h <;> rw [h] at hJ <;> simp at hJ; omega
  · have he : ((d:ℤ)*z^2)%4 = 1 := by omega
    rw [Int.mul_emod] at he
    have dm : d % 4 = 1 := by
      rcases square_mod_four z with m|m <;> rw [m] at he <;> simp at he; omega
    rw [e, jacobiSym.neg _ oddD, ZMod.χ₄_nat_three_mod_four hd, jacobiSym.mul_left,
        jacobiSym.pow_left, jacobiSym.quadratic_reciprocity_one_mod_four dm oddD] at hJ
    rcases hz with h|h <;> rw [h] at hJ <;> simp at hJ; omega

theorem no_square {A z : ℤ} {D : ℕ}
    (hd : D % 4 = 3) (ha : A % 4 = 3) (hJ : J(A | D) = 1)
    (fac : A = z^2 ∨ A = -(z^2)) : False := by
  have bad := obstruction (d := 1) (z := z) hd ha hJ (by simpa using fac)
  norm_num at bad

#print axioms obstruction
#print axioms no_square

end FirstPrimes.SquarefreeSign
