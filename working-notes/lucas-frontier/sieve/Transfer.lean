import FirstPrimes.QuarterObstruction

/-! The first ratio and a chain link in the last section of unbounded.md. -/
namespace LucasTransfer

theorem anchor {x y c v r : ℤ}
    (hx : r ∣ x - (c - 5*v)) (hy : r ∣ y - (c - 4*v)) :
    r ∣ (5*y - 4*x) - c := by
  have h := dvd_sub (dvd_mul_of_dvd_right hy 5) (dvd_mul_of_dvd_right hx 4)
  convert h using 1
  ring

theorem link {r p g h a b D x y C : ℤ}
    (hr : 0 < r) (hp : 100000 ≤ p)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (small : a+b ≤ 1400)
    (ag : g = D*a) (bh : h = D*b)
    (prime : IsCoprime r D)
    (hx : p*|x| ≤ 70*r) (hy : p*|y| ≤ 70*r)
    (cg : r ∣ g*x-C) (ch : r ∣ h*y-C) :
    g*x = h*y := by
  have sub : r ∣ D*(a*x-b*y) := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, ← ag, ← bh]
    simpa using dvd_sub cg ch
  have div : r ∣ a*x-b*y := prime.dvd_of_dvd_mul_left sub
  have bnd : |a*x-b*y| < r := by
    have n : 0 < p := by omega
    apply lt_of_mul_lt_mul_left _ n.le
    calc
      _ ≤ p*(|a*x|+|b*y|) := mul_le_mul_of_nonneg_left (abs_sub _ _) n.le
      _ = a*(p*|x|) + b*(p*|y|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        ring
      _ ≤ a*(70*r) + b*(70*r) := by gcongr
      _ = (70*(a+b))*r := by ring
      _ < p*r := mul_lt_mul_of_pos_right (by omega) hr
  have z : a*x-b*y = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs div (by
    rw [abs_lt] at bnd
    omega)
  rw [ag,bh,mul_assoc,mul_assoc,sub_eq_zero.mp z]

#print axioms anchor
#print axioms link
end LucasTransfer
