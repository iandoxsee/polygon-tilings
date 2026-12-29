import HalfProjection
import Mathlib.Tactic.LinearCombination

/-! Eliminate the same oriented table from two levels while retaining
a character and allowing arbitrary additive constants. -/
namespace FirstPrimes.HalfProjection
open Finset
variable {G : Type*} [CommGroup G]

def shifts (S : Finset G) (f : G → Bit) (x : G) := ∑ i ∈ S, f (i*x)

theorem commute (S T : Finset G) (f : G → Bit) (x : G) :
    shifts S (shifts T f) x = shifts T (shifts S f) x := by
  unfold shifts
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm]

theorem shifted_character (S : Finset G) (χ : G → Bit)
    (hom : ∀ i x, χ (i*x) = χ i + χ x) (b : Bit) (x : G) :
    shifts S (fun y => χ y + b) x = (∑ i ∈ S, χ i) + (S.card : Bit) * (χ x + b) := by
  simp only [shifts, hom, add_assoc, sum_add_distrib, sum_const, nsmul_eq_mul, mul_add]

/-- S is the proper level and T is the full level. For the second
pair of crossings take the zero character and include the fixed
midpoint correction in A. -/
theorem two_levels (S T : Finset G) (A R χ : G → Bit) (b c : Bit)
    (hom : ∀ i x, χ (i*x) = χ i + χ x)
    (par : (S.card : Bit) = (T.card : Bit))
    (proper : ∀ y, shifts S A y = χ y + b)
    (full : ∀ y, shifts T A y = χ y + c + R y) :
    ∀ x, shifts S R x = shifts S R 1 := by
  have eq (x : G) :
      ((∑ i ∈ S, χ i) + (S.card : Bit) * (χ x + c)) + shifts S R x =
      (∑ i ∈ T, χ i) + (S.card : Bit) * (χ x + b) := by
    rw [← shifted_character S χ hom c x, par, ← shifted_character T χ hom b x]
    have h := commute S T A x
    simpa only [shifts, sum_add_distrib] using
      (show shifts S (fun y => χ y + c + R y) x = shifts T (fun y => χ y + b) x by
         rw [← funext full, ← funext proper]; exact h)
  intro x
  apply sub_eq_zero.mp
  linear_combination eq x - eq 1

#print axioms commute
#print axioms shifted_character
#print axioms two_levels
end FirstPrimes.HalfProjection
