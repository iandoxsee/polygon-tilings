import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace FirstPrimes.ProjectedThirds

-- At the omitted prime, the three lifts have residues r + i*u.
-- For a fixed sign the unit target selects exactly one of them.
theorem uniqueLift : ∀ r u y z : ZMod 3, u ≠ 0 → y ≠ 0 → z ≠ 0 →
    ∃ i : ZMod 3, r+i*u ≠ 0 ∧ (r+i*u)*y = z ∧
      ∀ j : ZMod 3, (r+j*u)*y = z → j = i := by
  decide

-- Recover the original k congruence at modulus 3U from the deleted row
-- by writing c = 3a. The new cone inequality is the same after scaling.
theorem deleted (b a y k U Z : ℤ) (hg : Int.gcd (2*b) 3 = 1) :
    ((2*b ∣ b - a*y - k*U) ∧ |a*y + k*U| * 3 ≤ b*Z) ↔
    ((2*b ∣ b - (3*a)*y - k*(3*U)) ∧ |(3*a)*y + k*(3*U)| ≤ b*Z) := by
  rw [show b - (3*a)*y - k*(3*U) = 3*(b-a*y-k*U)-2*b by ring,
      show (3*a)*y + k*(3*U) = (a*y + k*U)*3 by ring, abs_mul,
      show |(3:ℤ)| = 3 by decide]
  apply and_congr_left'
  constructor
  · intro h
    exact dvd_sub (dvd_mul_of_dvd_right h 3) (dvd_refl _)
  · intro h
    have hm := dvd_add h (dvd_refl (2*b))
    rw [sub_add_cancel] at hm
    exact Int.dvd_of_dvd_mul_right_of_gcd_one hm hg

-- Absolute k in [0,b] folds to b-k. The two lifts of that residue to
-- modulus 4b have magnitudes b-k and b+k.
theorem oneThird (b k : ℤ) (hb : 0 < b) (hk : 0 ≤ k) (avoid : 3*k ≠ b) :
    (3*k < b ↔ ((3*(b-k) < 2*b) ↔ (3*(b+k) < 2*b))) := by
  omega

-- At k = ±b the two projected comparisons are intervals in j = y/b.
theorem endpoints (b c U Z j : ℤ) (hb : 0 < b) :
    ((b*U+c*(b*j) ≤ b*Z) ↔ c*j ≤ Z-U) ∧
    ((b*U-c*(b*j) ≤ b*Z) ↔ -c*j ≤ Z-U) := by
  rw [show b*U+c*(b*j) = b*(U+c*j) by ring,
      show b*U-c*(b*j) = b*(U-c*j) by ring,
      mul_le_mul_iff_right₀ hb, mul_le_mul_iff_right₀ hb, neg_mul]
  omega

#print axioms uniqueLift
#print axioms deleted
#print axioms oneThird
#print axioms endpoints
end FirstPrimes.ProjectedThirds
