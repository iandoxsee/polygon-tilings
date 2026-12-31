import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two

/-! The odd-order kernel argument in odd-rays.md.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.OddTelescope

/-- F j is a prefix sum of floors at the j-th translate. If all adjacent
differences agree, an odd return forces the common bit to vanish. -/
theorem cancel (F : ℕ → ZMod 2) (p : ℕ) (hp : Odd p)
    (back : F p = F 0)
    (miss : ∀ j < p, F (j+1) - F j = F 1 - F 0) : F 1 = F 0 := by
  have constant : ∀ k ≤ p, F k = F 0 + k • (F 1 - F 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [succ_nsmul, ← add_assoc, ← ih (by omega), ← miss k hk]
      exact (add_sub_cancel _ _).symm
  have h := constant p le_rfl
  rw [back] at h
  obtain ⟨k, rfl⟩ := hp
  rw [succ_nsmul, two_mul, add_nsmul, CharTwo.add_self_eq_zero, zero_add] at h
  exact sub_eq_zero.mp (add_left_cancel ((add_zero (F 0)).trans h)).symm

#print axioms cancel
end FirstPrimes.OddTelescope
