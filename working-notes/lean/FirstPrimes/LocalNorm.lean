import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic

/-! A local step in the proposed even-C repair. The unit, residue field and
trace hypotheses still have to be established at the place in question. -/
namespace FirstPrimes.LocalNorm

variable {R k : Type} [CommRing R] [IsDomain R] [CommRing k] [IsDomain k]

theorem obstruction (red : R →+* k) (tr : k →+ ZMod 2)
    (two : (2:R) ≠ 0) (char : (2:k) = 0)
    (ker : ∀ r, red r = 0 → (2:R) ∣ r)
    (frob : ∀ z, tr (z^2) = tr z)
    (a b : R) (odd : tr (red a * red b) ≠ 0)
    (x y : R) : x^2 - (1+2*a)*y^2 ≠ 1+2*b := by
  intro eq
  have e := congrArg red eq
  simp only [map_sub, map_add, map_pow, map_mul, map_one, map_ofNat, char, zero_mul,
    add_zero, one_mul] at e
  have es : (red (x-y-1))^2 = 0 := by
    rw [map_sub, map_sub, map_one]
    linear_combination e + (-(red x)*(red y)-red x+(red y)^2+red y+1) * char
  obtain ⟨s, hs⟩ := ker _ (pow_eq_zero es)
  have ex : x = 1+y+2*s := by linear_combination hs
  rw [ex] at eq
  have eb : b = y - a*y^2 + 2*(s + s*y + s^2) := by
    apply mul_left_cancel₀ two
    linear_combination -eq
  have er : red a * red b = red a * red y - (red a * red y)^2 := by
    rw [eb, map_add, map_sub, map_mul, map_pow, map_mul, map_ofNat, char, zero_mul,
      add_zero]
    ring
  apply odd
  rw [er, map_sub, frob, sub_self]

/-- Clearing a nonunit denominator would give two even coordinates. -/
theorem imprimitive (red : R →+* k)
    (two : (2:R) ≠ 0) (char : (2:k) = 0)
    (ker : ∀ r, red r = 0 → (2:R) ∣ r)
    (a b x y z : R) (unit : red a ≠ 0)
    (eq : x^2 - (1+2*a)*y^2 = (1+2*b)*(2*z)^2) :
    (2:R) ∣ x ∧ (2:R) ∣ y := by
  have e := congrArg red eq
  simp only [map_sub, map_add, map_pow, map_mul, map_one, map_ofNat, char, zero_mul,
    add_zero, one_mul, zero_pow (by decide : 2 ≠ 0)] at e
  have es : (red (x-y))^2 = 0 := by
    rw [map_sub]
    linear_combination e + (-(red x)*(red y)+(red y)^2) * char
  obtain ⟨s, hs⟩ := ker _ (pow_eq_zero es)
  have ex : x = y + 2*s := by linear_combination hs
  rw [ex] at eq
  have ea : a*y^2 = 2 * (s*y+s^2-(1+2*b)*z^2) := by
    apply mul_left_cancel₀ two
    linear_combination -eq
  have r := congrArg red ea
  rw [map_mul, map_pow, map_mul, map_ofNat, char, zero_mul] at r
  have ry : red y = 0 := pow_eq_zero ((mul_eq_zero.mp r).resolve_left unit)
  exact ⟨ker _ (by rw [ex, map_add, ry, map_mul, map_ofNat, char, zero_mul, add_zero]),
    ker _ ry⟩

end FirstPrimes.LocalNorm
