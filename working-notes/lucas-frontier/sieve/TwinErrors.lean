import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace FirstPrimes.TwinErrors
abbrev Bit := ZMod 2
variable {G : Type*} [Fintype G] [DecidableEq G] [CommGroup G]

-- Translate the first word rather than the second in both inner products.
theorem symmetry (Y U : G → Bit) (a b : G)
    (points : ∀ x, Y x = U x + (if x = a then 1 else 0) + (if x = b then 1 else 0))
    (auto : ∀ t, (∑ x, Y (t*x)*Y x) = 0)
    (orth : ∀ t, (∑ x, Y (t*x)*U x) = 0) (t : G) :
    Y (t*a) = Y (t*b) := by
  have h := auto t
  have e : (∑ x, Y (t*x)*Y x) =
      (∑ x, Y (t*x)*U x) + Y (t*a) + Y (t*b) := by
    calc
      _ = ∑ x, Y (t*x)*(U x + (if x = a then 1 else 0) + (if x = b then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [← points]
      _ = _ := by simp [mul_add, Finset.sum_add_distrib, mul_ite]
  rw [e, orth, zero_add] at h
  apply add_right_cancel (b := Y (t*b))
  rw [h, ← two_mul, show (2 : Bit) = 0 by decide, zero_mul]

-- If a magnitude starts inside the sixth, the larger dilate is outside it.
theorem separate (u x : ℕ) (lo : u < 24*x) (hi : 18*x < u) :
    6*(2*x) < u ∧ u < 6*(5*x) ∧ 2*(5*x) < u := by omega

#print axioms symmetry
#print axioms separate
end FirstPrimes.TwinErrors
