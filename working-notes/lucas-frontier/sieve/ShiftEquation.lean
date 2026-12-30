import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! Binary difference equation for the two comparisons in opposite-sign.md.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.ShiftEquation
open Finset
abbrev Bit := ZMod 2

private theorem twice (x : Bit) : x + x = 0 := by
  rw [← two_mul]
  have h : (2 : Bit) = 0 := by decide
  rw [h, zero_mul]

variable {A : Type*} [CommRing A]

def equation (f : A → Bit) (s x : A) : Bit :=
  f (x + 2*s) + f (x - 2*s) + f x + f (3*x)

def diff (f : A → Bit) (s x : A) : Bit :=
  f (x + 3*s) + f (x - 3*s)

/-- Choose s so that 2*s = 1 for the paper's normalization. -/
theorem differentiate (f : A → Bit) (s x : A) :
    equation f s (x+s) + equation f s (x-s) = diff f s x + diff f s (3*x) := by
  unfold equation diff
  rw [show x+s+2*s = x+3*s by ring, show x+s-2*s = x-s by ring,
      show x-s+2*s = x+s by ring, show x-s-2*s = x-3*s by ring,
      mul_add, mul_sub]
  linear_combination twice (f (x-s)) + twice (f (x+s))

/-- On the folded nonzero labels, T acts by tripling. The two possible
error locations are a and T a. This includes the case D = 0. -/
theorem folded {G : Type*} [Fintype G] [DecidableEq G]
    (T : Equiv.Perm G) (a : G) (v : G → Bit) (K D : Bit)
    (cycle : ∀ x, ∃ n : ℕ, T^[n] a = x)
    (eqn : ∀ x, v x + v (T x) =
      (if x = a then K + D else 0) + (if x = T a then D else 0)) :
    K = 0 ∧ ∃ c : Bit, ∀ x, v x = c + (if x = T a then D else 0) := by
  have hsum := congrArg (fun w : G → Bit => ∑ x, w x) (funext eqn)
  simp only [sum_add_distrib, Equiv.sum_comp T v, twice, sum_ite_eq',
    mem_univ, if_true] at hsum
  rw [add_assoc, twice, add_zero] at hsum
  have hK : K = 0 := hsum.symm
  subst K
  refine ⟨rfl, v a + (if a = T a then D else 0), ?_⟩
  intro x
  obtain ⟨n, rfl⟩ := cycle x
  induction n with
  | zero => simp [add_assoc, twice]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have e := eqn (T^[n] a)
    rw [zero_add, ih] at e
    simp only [T.injective.eq_iff]
    generalize (if T^[n] a = T a then D else 0) = b at e
    generalize (if T^[n] a = a then D else 0) = r at e ⊢
    generalize v a + (if a = T a then D else 0) = c at e ⊢
    linear_combination e - twice c

#print axioms differentiate
#print axioms folded
end FirstPrimes.ShiftEquation
