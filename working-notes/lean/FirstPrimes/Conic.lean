import FirstPrimes.Recurrence
import Mathlib.Data.ZMod.Basic

/-! The eight residues in §5 of the even-parameter note. -/
namespace FirstPrimes.Conic
open Lucas
abbrev K := ZMod 257
def X (x : K) (n : ℕ) := 129 * V (2*x) 1 n

def orbit (x : K) : Prop :=
  x = 15 ∨ x = 51 ∨ x = 52 ∨ x = 76 ∨ x = 181 ∨ x = 205 ∨ x = 206 ∨ x = 242

def f30 (x : K) : K := 256*x^8 + 448*x^6 + 224*x^4 + 32*x^2 + 1

theorem compose (x : K) (m n : ℕ) (h : Odd m) :
    X x (m*n) = X (X x m) n := by
  unfold X
  rw [V_mul, h.neg_pow, one_pow, neg_neg, ← mul_assoc (2 : K) 129,
    show (2:K)*129 = 1 by decide, one_mul]

theorem closed (x : K) (h : orbit x) : orbit (X x 3) ∧ orbit (X x 5) := by
  rcases h with h|h|h|h|h|h|h|h <;> subst x <;> unfold orbit <;> decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem outputs (x : K) (h : orbit x) : ∀ y : K, f30 x ≠ y^2 := by
  have test : ∀ y : K, (101:K) ≠ y^2 ∧ (106:K) ≠ y^2 ∧
      (149:K) ≠ y^2 ∧ (154:K) ≠ y^2 := by decide
  have values : f30 x = 101 ∨ f30 x = 106 ∨ f30 x = 149 ∨ f30 x = 154 := by
    rcases h with h|h|h|h|h|h|h|h <;> subst x <;> decide
  intro y
  obtain ⟨a,b,c,d⟩ := test y
  rcases values with h|h|h|h <;> rw [h] <;> assumption

theorem orbit_all (x : K) (h : x = 76 ∨ x = -76) (i j : ℕ) :
    orbit (X x (3^i*5^j)) := by
  have h3 : Odd (3 : ℕ) := by decide
  have h5 : Odd (5 : ℕ) := by decide
  induction j with
  | zero =>
    rw [pow_zero, mul_one]
    induction i with
    | zero =>
      rcases h with h|h <;> subst x <;> unfold orbit <;> decide
    | succ i ih =>
      rw [pow_succ, compose _ _ _ (show Odd ((3:ℕ)^i) from h3.pow)]
      exact (closed _ ih).1
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, compose _ _ _ ((show Odd ((3:ℕ)^i) from h3.pow).mul (show Odd ((5:ℕ)^j) from h5.pow))]
    exact (closed _ ih).2

theorem nonsquare (x : K) (h : x = 76 ∨ x = -76) (i j : ℕ) (y : K) :
    f30 (X x (3^i*5^j)) ≠ y^2 :=
  outputs _ (orbit_all x h i j) y

end FirstPrimes.Conic
