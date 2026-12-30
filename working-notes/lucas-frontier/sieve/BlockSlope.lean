import Mathlib.Tactic.Ring

namespace BlockSlope

-- For block index i = D*x/q with D = d*t, use block with d and t*x.
theorem upper_floor (a t q H x : ℕ) (hq : 0 < q) :
    ((t + a * q) * x) / (H * q) = (a * x + t * x / q) / H := by
  rw [Nat.mul_comm H, ← Nat.div_div_eq_div_mul]
  have e : (t+a*q)*x = t*x + q*(a*x) := by ring
  rw [e, Nat.add_mul_div_left _ _ hq, Nat.add_comm]

theorem block (D q x : ℕ) (h : 0 < D) :
    (D*x/q) / D = x/q := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm q, Nat.mul_div_mul_left _ _ h]

theorem paired_shift (i a r H x : ℕ) (h : 0 < H) (ho : r % 2 = 1) :
    ((a*(x+H)+i)/H + r*(x+H)/H + (x+H)/H) % 2 =
      ((a*x+i)/H + r*x/H + x/H + a) % 2 := by
  have e : a*(x+H)+i = (a*x+i) + H*a := by ring
  have f : r*(x+H) = r*x + H*r := by ring
  rw [e,f,Nat.add_mul_div_left _ _ h,Nat.add_mul_div_left _ _ h,Nat.add_div_right _ h]
  omega

#print axioms upper_floor
#print axioms block
#print axioms paired_shift
end BlockSlope
