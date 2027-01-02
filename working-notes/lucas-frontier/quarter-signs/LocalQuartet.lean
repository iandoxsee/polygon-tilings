import TwoProbes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.CharP.Two

namespace Granville.LocalQuartet
variable {K : Type*} [Field K]
def digit (a b c d : K) := c/(a-c) + d/(b-d)

/-- In characteristic two this checks the first Kummer column.
    Permuting the labels tests the two other nonzero torsion points. -/
theorem invisible (a b c d h : K)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    (digit a b c d = digit a b d c ∧ digit a b c d + 1 + h = 0) ↔
    (a*b = c*d ∧ h = 0) := by
  have ac' := sub_ne_zero.mpr ac
  have bd' := sub_ne_zero.mpr bd
  have ad' := sub_ne_zero.mpr ad
  have bc' := sub_ne_zero.mpr bc
  have diff : (digit a b c d - digit a b d c) * ((a-c)*(b-d)*(a-d)*(b-c)) =
      (b-a)*(c-d)*(a*b-c*d) := by
    unfold digit
    field_simp
    ring
  have second : (digit a b c d + 1) * ((a-c)*(b-d)) = a*b-c*d := by
    unfold digit
    field_simp
    ring
  have iff1 : digit a b c d = digit a b d c ↔ a*b = c*d := by
    rw [← sub_eq_zero, ← sub_eq_zero (a := a*b)]
    have eq := congrArg (fun z : K => z = 0) diff
    simpa [mul_eq_zero, ac',bd',ad',bc',sub_ne_zero.mpr ab.symm,sub_ne_zero.mpr cd] using eq
  rw [iff1]
  by_cases e : a*b = c*d
  · have z := mul_right_cancel₀ (mul_ne_zero ac' bd')
        (second.trans ((sub_eq_zero.mpr e).trans (zero_mul _).symm))
    rw [z,zero_add]
  · simp [e]

variable [CharP K 2]
theorem odd (q u v w : K)
    (p : 1+q+u ≠ 0) (r : 1+q+v ≠ 0) (ne : u ≠ v)
    (hw : w = u/(1+q+u) + v/(1+q+v)) :
    (w = 0 ↔ 1+q = 0) ∧ (w = 1 ↔ (1+q)^2 + u*v = 0) := by
  have tw : (2:K) = 0 := CharP.cast_eq_zero K 2
  have diff : u+v ≠ 0 := by
    intro bad
    apply ne
    linear_combination bad - v * tw
  have one : w*((1+q+u)*(1+q+v)) = (u+v)*(1+q) := by
    rw [hw]
    field_simp
    linear_combination (u*v)*tw
  have two : (1-w)*((1+q+u)*(1+q+v)) = (1+q)^2+u*v := by
    linear_combination -one
  constructor
  · simpa [mul_eq_zero,p,r,diff] using congrArg (fun z : K => z=0) one
  · simpa [mul_eq_zero,p,r,sub_eq_zero,eq_comm (a := (1:K))] using
      congrArg (fun z : K => z=0) two

open Granville.TwoProbes
def bits (exps : List Nat) := (exps.map fun j => 2^j).sum
def factors (xs : List Nat) := xs.foldl pm 1
theorem factorizations :
    bits [30,22,17,13,8,0] =
      factors [3,3,3,3,7,31,bits [10,9,6,4,3,1,0],bits [10,9,7,6,4,1,0]] ∧
    bits [14,10,9,5,4,0] = factors [3,3,3,3,7,19,25] := by decide +kernel

/-- Multiply a degree < 10 residue by Z, reducing by a monic degree-ten polynomial. -/
def step (m a : Nat) : Nat := if a < 512 then 2*a else (2*a) ^^^ m
def shift (m : Nat) (a : Nat) : Nat → Nat
  | 0 => a
  | i+1 => step m (shift m a i)

/-- Consecutive Dickson residues at Z^k in the indicated quotient ring. -/
def dickson (m k : Nat) : Nat → Nat × Nat
  | 0 => (0,2^k)
  | n+1 =>
    let (a,b) := dickson m k n
    (b, a ^^^ shift m b k)

set_option maxRecDepth 4000 in
theorem differentOrders :
    (dickson 1627 3 341).1 = 0 ∧ (dickson 1627 5 341).1 ≠ 0 ∧
    (dickson 1747 3 41).1 = 0 ∧ (dickson 1747 5 41).1 ≠ 0 := by decide +kernel

def coprime (m : Nat) (inverses : List Nat) : Bool :=
  (([2,4,8,16,32].zip inverses).all fun q =>
    (shift m q.2 q.1 ^^^ shift m q.2 1) == 1)
theorem noSmallFactors :
    coprime 1627 [283,655,417,128,238] = true ∧
    coprime 1747 [295,97,978,973,333] = true := by decide +kernel

#print axioms noSmallFactors
#print axioms differentOrders
#print axioms invisible
#print axioms odd
#print axioms factorizations
end Granville.LocalQuartet
