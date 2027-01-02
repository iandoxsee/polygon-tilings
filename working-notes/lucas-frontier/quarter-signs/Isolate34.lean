import Repeat34

namespace Granville.Isolate34
open Repeat34 Real Audit27 ExceptionAudit

/-- Only one sign comparison is needed. No second point, either real
or integral, is used here. The two masses are on prime powers of |Q|. -/
theorem pair {A B x y q u X W Z r : ℝ}
    (a : 1 ≤ A) (b : 1 ≤ B) (hx : 0 < x) (hy : 0 < y)
    (size : A*B=q) (rootsize : x*y=q)
    (rlarge : 12*u ≤ r) (ularge : 32*q^2+1 ≤ u)
    (scale : |X-2*r*log x| ≤ 2) (total : |X-W| ≤ 2) (lo : W ≤ X)
    (minus : |r*log A-Z| ≤ 2) (bias : |2*Z-W| ≤ W/u) :
    |A-x| ≤ 1/8 ∧ |B-y| ≤ 1/8 := by
  have hq : 1 ≤ q := by nlinarith
  have hu : 2 ≤ u := by nlinarith
  have ha : 0 < A := by linarith
  have hb : 0 < B := by linarith
  have aq : A ≤ q := by nlinarith
  have bq : B ≤ q := by nlinarith
  have t := row rlarge hu scale total lo minus bias
  have w := precision ha aq ularge t
  constructor
  · exact Repeat34.round ha hx hq aq w
  · apply Repeat34.round hb hy hq bq
    rw [complementary ha hb hx hy (size.trans rootsize.symm)]
    exact w

/-- If the roots have equal modulus, rounding makes the two coprime
parts of |Q| equal. Admissibility gives |Q| ≥ 2 in this case. -/
theorem nonreal {A B : ℕ} {x : ℝ}
    (cp : Nat.Coprime A B) (big : 2 ≤ A*B)
    (a : |(A:ℝ)-x| ≤ 1/8) (b : |(B:ℝ)-x| ≤ 1/8) : False := by
  have t : (A:ℤ) = B := by
    apply intGap
    push_cast
    exact abs_lt.mpr ⟨by linarith [(abs_le.mp a).1,(abs_le.mp b).2],
      by linarith [(abs_le.mp a).2,(abs_le.mp b).1]⟩
  have ab : A=B := by exact_mod_cast t
  subst B
  have one : A=1 := by simpa [Nat.Coprime] using cp
  rw [one] at big
  omega

/-- The rational height cutoff can be applied to either sign and
any correction once the S-integral bound has been established. -/
theorem height {P Q : ℤ} {n : ℕ} (hp : Admissible P Q) (hn : 30<n)
    {r h B : ℝ}
    (lower : r*log 2 ≤ h)
    (bound : ∀ m : ℕ, clean n (last P Q n) = m*m → h ≤ B)
    (large : B < r*log 2) : LayerPrimitive.HasWitness P Q n := by
  apply (clean_iff hp (by omega : 12<n)).mpr
  rintro ⟨m,e⟩
  exact large.not_ge (lower.trans (bound m e))

/-- The terminal contradiction uses the first non-vanishing coefficient
after reversing the residual. A rational root forces denominator divisibility. -/
theorem denominator {a b lead rest : ℤ} (k : ℕ)
    (cop : IsCoprime a b) (zero : lead*b^k + a*rest = 0) :
    a ∣ lead := by
  apply (show IsCoprime a (b^k) from cop.pow_right).dvd_of_dvd_mul_right
  exact ⟨-rest,by linarith⟩

theorem integral {a b err lead rest m : ℤ} (k : ℕ)
    (dv : m ∣ err) (small : |err| < m)
    (cop : IsCoprime a b)
    (residual : err = 0 → lead*b^k + a*rest = 0)
    (nz : lead ≠ 0) (big : |lead| < a) : False :=
  tail dv small (fun z => denominator k cop (residual z)) nz big

#print axioms pair
#print axioms nonreal
#print axioms height
#print axioms integral
end Granville.Isolate34
