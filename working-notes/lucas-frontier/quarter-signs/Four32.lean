import Recovery31

namespace Granville.Four32

/-- Norm in a biquadratic algebra. -/
def norm4 (a b c d f g : ℤ) : ℤ :=
  (a^2 + b^2*f - g*(c^2+d^2*f))^2 - 4*f*(a*b-g*c*d)^2

def value (a b c d x y : ℤ) := a+b*x+c*y+d*x*y

theorem branches (a b c d x y : ℤ) :
    norm4 a b c d (x^2) (y^2) =
      value a b c d x y * value a b c d x (-y) *
      value a b c d (-x) y * value a b c d (-x) (-y) := by
  unfold norm4 value
  ring

/-- The real branch gets a smaller cap. Each other part must be large,
even if the real branch takes none of the primes. -/
theorem balance {M A u v w z C J L : ℕ}
    (a : 0 < A)
    (cover : A ≤ 4 * (u*v*w*z))
    (hu : u^J * M^J ≤ C * M^L * A^J)
    (hw : w^J ≤ C*M^L) (hz : z^J ≤ C*M^L) :
    M^J ≤ (4*v)^J * (C*M^L)^3 := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul hu hw) hz
  have t := Nat.mul_le_mul_left ((4*v)^J) h
  apply Nat.le_of_mul_le_mul_right _ (pow_pos a J)
  calc
    M^J * A^J ≤ M^J * (4*(u*v*w*z))^J :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cover J)
    _ = (4*v)^J * (u^J * M^J * w^J * z^J) := by simp only [mul_pow]; ring
    _ ≤ _ := t
    _ = (4*v)^J * (C*M^L)^3 * A^J := by ring

theorem incompatible {M A u v w z C J L : ℕ}
    (a : 0 < A)
    (cover : A ≤ 4 * (u*v*w*z))
    (hu : u^J * M^J ≤ C * M^L * A^J)
    (gap : A^J * (C*M^L) < M^J) : False := by
  have e : 0 < u := by
    by_contra! t
    simp [Nat.eq_zero_of_le_zero t] at cover
    omega
  have lo : M^J ≤ u^J * M^J := Nat.le_mul_of_pos_left _ (pow_pos e _)
  exact (not_lt_of_ge (lo.trans hu)) ((mul_comm ..).trans_lt gap)

#print axioms branches
#print axioms balance
#print axioms incompatible
end Granville.Four32
