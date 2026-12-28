import Mathlib.Tactic.Ring

/-! Decimation and the prime-five substitutions over arbitrary commutative rings. -/
namespace FirstPrimes.Lucas

variable {R : Type} [CommRing R] (p c : R)

def U : ℕ → R
  | 0 => 0
  | 1 => 1
  | n+2 => p * U n.succ + c * U n

def V : ℕ → R
  | 0 => 2
  | 1 => p
  | n+2 => p * V n.succ + c * V n

def Follows (a : ℕ → R) := ∀ n, a (n+2) = p * a (n+1) + c * a n

theorem jump (a : ℕ → R) (ha : Follows p c a) (m n : ℕ) :
    a (n+2*m) = V p c m * a (n+m) - (-c)^m * a n := by
  induction m using Nat.twoStepInduction generalizing n with
  | zero => simp [V]; ring
  | one => rw [show 2 * 1 = 2 by rfl, ha, V]; ring
  | more i hi hi' =>
    rw [show n+2*(i+2) = (n+2+2*i)+2 by omega, ha,
        show n+2+2*i+1 = n+1+2*(i+1) by omega, hi' (n+1), hi (n+2), ha n,
        show n+1+(i+1) = n+(i+2) by omega, show n+2+i = n+(i+2) by omega,
        V, pow_succ, pow_succ]
    ring

theorem sampled (a : ℕ → R) (ha : Follows p c a) (m : ℕ) :
    Follows (V p c m) (-(-c)^m) (fun k => a (m*k)) := by
  intro k
  change a (m*(k+2)) = V p c m * a (m*(k+1)) + -(-c)^m * a (m*k)
  rw [mul_add, mul_comm m 2, jump p c a ha, mul_add m k 1, mul_one]
  ring

theorem U_mul (m k : ℕ) :
    U p c (m*k) = U p c m * U (V p c m) (-(-c)^m) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more i hi hi' =>
    have step := sampled p c (U p c) (fun n => by rw [U]) m i
    dsimp only at step
    rw [step, hi, hi', U.eq_3]
    ring

theorem V_mul (m k : ℕ) :
    V p c (m*k) = V (V p c m) (-(-c)^m) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [V]
  | one => simp [V]
  | more i hi hi' =>
    have step := sampled p c (V p c) (fun n => by rw [V]) m i
    dsimp only at step
    rw [step, hi, hi', V.eq_3]

theorem U_five : U p c 5 = p^4 + 3*p^2*c + c^2 := by
  simp [U]
  ring

theorem V_five : V p c 5 = p * (p^4 + 5*p^2*c + 5*c^2) := by
  simp [V]
  ring

theorem U_five_step (m : ℕ) (h : Odd m) :
    U p c (m*5) = U p c m * ((V p c m)^4 + 3*(V p c m)^2*c^m + (c^m)^2) := by
  rw [U_mul, U_five, h.neg_pow, neg_neg]

theorem V_five_step (m : ℕ) (h : Odd m) :
    V p c (m*5) = V p c m * ((V p c m)^4 + 5*(V p c m)^2*c^m + 5*(c^m)^2) := by
  rw [V_mul, V_five, h.neg_pow, neg_neg]

/-- Denominator-free identity, valid even when the sequence has zero terms. -/
theorem transfer25 (m : ℕ) (h : Odd m) :
    U p c (m*25) * U (V p c m) (c^m) 5 =
      U p c (m*5) * U (V p c m) (c^m) 25 := by
  rw [U_mul, U_mul p c m 5, h.neg_pow, neg_neg]
  ring

theorem transfer50 (m : ℕ) (h : Odd m) :
    V p c (m*25) * V (V p c m) (c^m) 5 =
      V p c (m*5) * V (V p c m) (c^m) 25 := by
  rw [V_mul, V_mul p c m 5, h.neg_pow, neg_neg, mul_comm]

end FirstPrimes.Lucas
