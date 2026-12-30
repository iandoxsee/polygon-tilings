import Mathlib.Tactic.Ring

namespace FirstPrimes.CenterLock

-- y is d times a position, A is d times the cutoff, L = d*m.
-- After multiplying by 1-d*M*k, use the representative m-s*(y-m).
theorem interior (L m A y s : ℤ) (hd : 3*m ≤ L)
    (positive : 0 < m) (hs : 0 ≤ s)
    (edge : (m < y ∧ y ≤ A) ∨ (A < y ∧ y < m))
    (h₁ : s*(A-m) ≤ m) (h₂ : s*(m-A) ≤ m) :
    let z := m-s*(y-m)
    0 ≤ z ∧ z < L ∧ ((z ≤ A ∨ L-A ≤ z) ↔ m ≤ A) := by
  dsimp
  rcases edge with h | h
  · have h0 := Int.mul_nonneg hs (show 0 ≤ y-m by omega)
    have h3 := Int.mul_le_mul_of_nonneg_left (show y-m ≤ A-m by omega) hs
    omega
  · have h0 := Int.mul_nonneg hs (show 0 ≤ m-y by omega)
    have h3 := Int.mul_le_mul_of_nonneg_left (show m-y ≤ m-A by omega) hs
    have hz : s*(y-m) = -(s*(m-y)) := by ring
    omega

-- At zero, hits of the multiplier s/2 require sx = 2y without wrap.
theorem half_hit (m K s x y : ℕ) (positive : 0 < y) (bound : (s+2)*K < m)
    (hx : x ≤ K) (hy : y ≤ K) (odd : s % 2 = 1) :
    (s*x % m = (2*y) % m ∨ (s*x + 2*y) % m = 0) ↔
      ∃ z, x = 2*z ∧ y = s*z := by
  have h := Nat.mul_le_mul_left s hx
  rw [Nat.add_mul] at bound
  rw [Nat.mod_eq_of_lt (show s*x < m by omega),
      Nat.mod_eq_of_lt (show 2*y < m by omega),
      Nat.mod_eq_of_lt (show s*x+2*y < m by omega)]
  constructor
  · intro e
    have eq : s*x = 2*y := by omega
    have even : x % 2 = 0 := by
      have he := congrArg (fun v => v % 2) eq
      change (s*x)%2 = (2*y)%2 at he
      rw [Nat.mul_mod, odd, one_mul, Nat.mod_mod, Nat.mul_mod 2, Nat.mod_self, zero_mul] at he
      exact he
    refine ⟨x/2, by omega, ?_⟩
    have calc1 : 2*y = 2*(s*(x/2)) := by
      calc
        _ = s*x := eq.symm
        _ = s*(2*(x/2)) := congrArg (s * ·) (by omega)
        _ = _ := by ring
    omega
  · rintro ⟨z, rfl, rfl⟩
    left
    ring

#print axioms interior
#print axioms half_hit
end FirstPrimes.CenterLock
