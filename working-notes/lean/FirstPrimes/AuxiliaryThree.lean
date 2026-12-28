import FirstPrimes.Adjacent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Local deductions in the unrestricted argument. The hypotheses are
instances of the four-term identity, scale/negation rules and unit values.
No assertion about a specific arithmetic or modular sum is assumed globally. -/
namespace FirstPrimes.AuxiliaryThree
open FirstPrimes.Adjacent

def Four (j : ℤ → ℤ → Bit) (c d : ℤ) : Prop :=
  j c d + j d c + j (c-d) d + j (c-d) c = 0

/-- Use c = y + 1 and b = y - 2, both multiples of three.
The three zero values at units in the manuscript leave the doubling
difference at b. -/
theorem two_equations (j : ℤ → ℤ → Bit) (y : ℤ)
    (h₁ : Four j (y+1) 1) (h₂ : Four j (y-2) y)
    (swap : ∀ a b, j a b = j (2*b) a)
    (neg : ∀ a b, j (-a) b = j a b)
    (u₁ : j 1 (y+1) = 0) (u₂ : j 2 (y+1) = 0)
    (u₃ : j 2 (y-2) = 0) :
    j y (y+1) = j (2*y) (y-2) + j y (y-2) := by
  unfold Four at *
  rw [show y+1-1=y by omega, swap (y+1) 1, mul_one, u₁, u₂, zero_add,
    zero_add] at h₁
  rw [show y-2-y= -2 by omega, neg, neg, u₃, add_zero, swap (y-2) y,
    ← mul_one (2:ℤ), ← swap  y 1] at h₂
  exact (show ∀ a b c d : Bit, a+b = 0 → c+d+a = 0 → b=c+d by decide)
    _ _ _ _ h₁ h₂

/-- If the values vanish on all positions touching 3, the four-term
law with a suitable sign forces symmetry on the other positions. -/
theorem symmetry (j : ℤ → ℤ → Bit) (x y : ℤ)
    (van : ∀ a b, a % 3 = 0 → j a b = 0)
    (neg₁ : ∀ a b, j (-a) b = j a b)
    (neg₂ : ∀ a b, j a (-b) = j a b)
    (hx : x % 3 ≠ 0) (hy : y % 3 ≠ 0)
    (h : Four j x y) (hn : Four j x (-y)) : j x y = j y x := by
  have eq : ∀ a b : Bit, a+b = 0 → a=b := by decide
  unfold Four at *
  by_cases e : (x-y)%3=0
  · rw [van _ _ e, van _ _ e, add_zero, add_zero] at h
    exact eq _ _ h
  · have en : (x- -y)%3=0 := by
      rw [Int.sub_emod] at e
      rw [sub_neg_eq_add,Int.add_emod]
      have cx : x % 3 = 1 ∨ x % 3 = 2 := by omega
      have cy : y % 3 = 1 ∨ y % 3 = 2 := by omega
      rcases cx with u|u <;> rcases cy with v|v <;> rw [u,v] at e ⊢ <;> (first | decide | exact False.elim (e (by decide)))
    rw [van _ _ en, van _ _ en, add_zero, add_zero, neg₁, neg₂] at hn
    exact eq _ _ hn

/-- Local edge cancellation at an interior vertex whose denominator
is divisible by three. -/
theorem shear (j : ℤ → ℤ → Bit) (c d : ℤ)
    (h : Four j (c+d) d)
    (symm : j (c+d) d = j d (c+d)) : j c d = j c (c+d) := by
  unfold Four at h
  rw [add_sub_cancel_right, symm] at h
  exact (show ∀ a b c : Bit, a+a+b+c=0 → b=c by decide) _ _ _ h

/-- The algebraic part of cotangent addition and duplication in the
four-term identity. Summation over units supplies a separate cancellation. -/
theorem cotangent_algebra {K : Type*} [Field K] [CharZero K]
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (hba : b - a ≠ 0) :
    let w := (a*b+1)/(b-a)
    let s := (a^2-1)/(2*a)
    let t := (b^2-1)/(2*b)
    2*a*b+w*(b-a)-a*t-b*s-w*(t-s)=2*(a*b-s*t) := by
  dsimp
  field_simp
  ring

end FirstPrimes.AuxiliaryThree
