import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace InertiaOverlap

-- Both x and y lie in the short list. There can be no modular wrap.
theorem no_wrap (s X x y m : ℕ) (bound : (s+1)*X < m)
    (hx : x ≤ X) (hy : y ≤ X) (pos : 0 < y) :
    (s*x % m = y % m ∨ (s*x + y) % m = 0) ↔ s*x = y := by
  have h := Nat.mul_le_mul_left s hx
  rw [Nat.add_mul, one_mul] at bound
  rw [Nat.mod_eq_of_lt (show s*x < m by omega),
      Nat.mod_eq_of_lt (show y < m by omega),
      Nat.mod_eq_of_lt (show s*x+y < m by omega)]
  omega

def hits (ok : ℕ → Bool) (X s : ℕ) :=
  ∑ x ∈ Finset.range (X+1), if ok x = true ∧ s*x ≤ X then (1:ℕ) else 0

-- The selected crossing at j has no other simultaneous crossing.
theorem one_jump (ok : ℕ → Bool) (X s t j : ℕ)
    (good : ok j = true) (sj : s*j ≤ X) (sj1 : X < s*(j+1))
    (tj : X < t*j) (tj1 : t*(j-1) ≤ X) (pos : 0 < s) :
    hits ok X s = hits ok X t + 1 := by
  have hj : j ≤ X := le_trans (Nat.le_mul_of_pos_left j pos) sj
  have single : (∑ x ∈ Finset.range (X+1), if x = j then (1:ℕ) else 0) = 1 := by
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
    · simp
    · intro i _ hi
      simp [hi]
  conv_rhs => rhs; rw [← single]
  unfold hits
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rcases lt_trichotomy x j with a | a | a
  · have e := Nat.mul_le_mul_left s (show x ≤ j by omega)
    have f := Nat.mul_le_mul_left t (show x ≤ j-1 by omega)
    simp [show s*x ≤ X by omega, show t*x ≤ X by omega, ne_of_lt a]
  · subst x
    simp [good, sj, not_le_of_gt tj]
  · have e := Nat.mul_le_mul_left s (show j+1 ≤ x by omega)
    have f := Nat.mul_le_mul_left t (show j ≤ x by omega)
    simp [show ¬s*x ≤ X by omega, show ¬t*x ≤ X by omega, ne_of_gt a]

#print axioms no_wrap
#print axioms one_jump
end InertiaOverlap
