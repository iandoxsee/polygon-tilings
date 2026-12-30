import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic

namespace FirstPrimes.DirectedGap

-- Pointwise cancellation after summing complete residue classes.
theorem cancel (y z J T : ℕ) (C : ZMod 2) (hne : y ≠ z) :
    let b : Prop → ZMod 2 := fun P => by classical exact if P then 1 else 0
    b (z < y) * (C + b (y ≤ T)) +
    b (z ≤ J) * (C + b (y ≤ T) + b (y < z)) =
    (b (z < y) + b (z ≤ J))*C +
    b (J < z ∧ z < y ∧ y ≤ T) + b (T < y ∧ y < z ∧ z ≤ J) := by
  classical
  dsimp
  split_ifs <;> first | omega | (ring_nf <;> simp [show (2 : ZMod 2) = 0 by decide])

-- The directed edge x to y with ratio (r+1)/r.
theorem nowrap (p A B r x y : ℕ) (ha : A < x) (hxy : x < y)
    (hb : y ≤ B) (hp : B < p) (bound : r*(B-A-1) < p+A)
    (ratio : (r*(y-x))%p = x%p) :
    x = r*(y-x) ∧ y = (r+1)*(y-x) := by
  have h := Nat.mul_le_mul_left r (show y-x ≤ B-A-1 by omega)
  rw [Nat.mod_eq_of_lt (show x < p by omega)] at ratio
  have lt : r*(y-x) < p := by
    by_contra hn
    rw [Nat.mod_eq_sub_mod (show p ≤ r*(y-x) by omega),
      Nat.mod_eq_of_lt (show r*(y-x)-p < p by omega)] at ratio
    omega
  rw [Nat.mod_eq_of_lt lt] at ratio
  rw [Nat.add_mul, one_mul]
  omega

#print axioms cancel
#print axioms nowrap
end FirstPrimes.DirectedGap
