import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! In both cubic twists, the nonconstant unit signature is incompatible
with the denominator of any rational point. This file starts from the
integral Kummer equation in a specified power basis. It does not establish
class number, units, the Kummer map, or the rank. Ian Doxsee used Astra 6.3
extensively. ChatGPT and Codex assisted with mathematics and checks. -/
namespace FirstPrimes.TwistResidues

set_option maxHeartbeats 2000000 in
theorem obstruction28 : ∀ a b c u v : ZMod 4,
    u = -a^2-2*a*c-b^2-2*c^2 →
    7*v^2 = a^2-2*a*b+4*a*c+2*b^2-2*b*c+4*c^2 →
    0 = 2*a*b+4*b*c+c^2 →
    2*u = 0 ∧ 2*v = 0 := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem obstruction36 : ∀ a b c u v : ZMod 4,
    u-3*v^2 = 2*a*c+b^2+3*c^2 →
    6*v^2 = a^2+6*a*c+3*b^2+2*b*c+9*c^2 →
    -3*v^2 = 2*a*b+6*b*c+c^2 →
    2*u = 0 ∧ 2*v = 0 := by decide +kernel

theorem force_even (u : ℤ) (h : 2*(u:ZMod 4) = 0) : 2 ∣ u := by
  have hh : 4 ∣ 2*u := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*u) 4).mp (by simpa using h)
  omega

variable {R : Type*} [CommRing R]

def Independent (t : R) :=
  ∀ i j k l m n : ℤ, (i:R) + j*t + k*t^2 = l + m*t + n*t^2 →
    i=l ∧ j=m ∧ k=n

theorem twist28 {t : R} (poly : t^3-t^2-2*t+1=0) (basis : Independent t)
    (a b c u v : ℤ) (cop : ¬(2 ∣ u ∧ 2 ∣ v))
    (eq : (u:R)+7*v^2*t = (t-1)*(a+b*t+c*t^2)^2) : False := by
  have e := basis u (7*v^2) 0 (-a^2-2*a*c-b^2-2*c^2)
    (a^2-2*a*b+4*a*c+2*b^2-2*b*c+4*c^2) (2*a*b+4*b*c+c^2) (by
      push_cast
      rw [show (u:R)+7*v^2*t+0*t^2 = (u:R)+7*v^2*t by ring,eq]
      apply sub_eq_zero.mp
      calc
        _ = (t^3-t^2-2*t+1)*(t^2*c^2+2*t*b*c+2*a*c+b^2+2*c^2) := by ring
        _ = 0 := by rw [poly, zero_mul])
  obtain ⟨h₁,h₂,h₃⟩ := e
  have f := obstruction28 a b c u v (by simpa using congrArg (Int.cast (R:=ZMod 4)) h₁)
    (by simpa using congrArg (Int.cast (R:=ZMod 4)) h₂)
    (by simpa using congrArg (Int.cast (R:=ZMod 4)) h₃)
  exact cop ⟨force_even u f.1,force_even v f.2⟩

theorem twist36 {t : R} (poly : t^3-3*t-1=0) (basis : Independent t)
    (a b c u v : ℤ) (cop : ¬(2 ∣ u ∧ 2 ∣ v))
    (eq : (u:R)-3*(t-1)^2*v^2 = t*(a+b*t+c*t^2)^2) : False := by
  have e := basis (u-3*v^2) (6*v^2) (-3*v^2) (2*a*c+b^2+3*c^2)
    (a^2+6*a*c+3*b^2+2*b*c+9*c^2) (2*a*b+6*b*c+c^2) (by
      push_cast
      apply sub_eq_zero.mp
      calc
        _ = ((u:R)-3*(t-1)^2*v^2) - t*(a+b*t+c*t^2)^2 +
          (t^3-3*t-1)*(t^2*c^2+2*t*b*c+2*a*c+b^2+3*c^2) := by ring
        _ = 0 := by rw [eq,sub_self,poly,zero_mul,add_zero])
  obtain ⟨h₁,h₂,h₃⟩ := e
  have f := obstruction36 a b c u v (by simpa using congrArg (Int.cast (R:=ZMod 4)) h₁)
    (by simpa using congrArg (Int.cast (R:=ZMod 4)) h₂)
    (by simpa using congrArg (Int.cast (R:=ZMod 4)) h₃)
  exact cop ⟨force_even u f.1,force_even v f.2⟩

theorem cubic36 (x : ℤ) : x^3-36*x^2+324*x-972 ≠ 0 := by
  have test : ∀ z : ZMod 7, z^3-36*z^2+324*z-972 ≠ 0 := by decide +kernel
  intro h
  exact test x (by simpa using congrArg (Int.cast (R:=ZMod 7)) h)

#print axioms obstruction28
#print axioms obstruction36
#print axioms force_even
#print axioms twist28
#print axioms twist36
#print axioms cubic36
end FirstPrimes.TwistResidues
