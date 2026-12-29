import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The last comparison in squareful.md, after reflection. -/

namespace SquarefulFour
open Finset

abbrev Bit := ZMod 2

def first (m c d t : ℕ) : Bit :=
  ∑ j ∈ range m, if 0 < j ∧ j ≤ d ∧ Nat.Coprime j m ∧ m - t*j ≤ c
    then (1 : Bit) else 0

def window (c h y : ℕ) : Bit :=
  if c < y ∧ y ≤ h then 1 else 0

def odds (m : ℕ) (f : ℕ → Bit) : Bit :=
  ∑ j ∈ range m, if j % 2 = 1 ∧ Nat.Coprime j m then f j else 0

def doubled (m l : ℕ) (f : ℕ → Bit) : Bit :=
  odds m (fun j => if j < 2*l then f j else 0)

/-- The first comparison requires a difference between -1 and -2.
The second requires a difference at 1 and 2. They cannot both hold. -/
theorem impossible {m c h d l : ℕ}
    (hm : m = 2*h+1) (hc : c ≤ h) (hd : d ≤ l) (hl : l ≤ h)
    (parity : odds m (window c h) = 0)
    (one : first m c d 1 ≠ first m c d 2)
    (two : doubled m l (fun j => window c h ((m+j)/2)) ≠
      doubled m l (window c h)) : False := by
  have big : h < 2*l := by
    by_contra small
    apply one
    unfold first
    apply sum_congr rfl
    intro j hj
    by_cases a : j ≤ d
    · have e : ¬ m - 1*j ≤ c := by omega
      have f : ¬ m - 2*j ≤ c := by omega
      simp only [e, f, and_false, if_false]
    · simp [a]
  apply two
  have left : doubled m l (fun j => window c h ((m+j)/2)) = 0 := by
    unfold doubled odds
    apply sum_eq_zero
    intro j hj
    by_cases a : j % 2 = 1
    · have e : ¬ (m+j)/2 ≤ h := by omega
      simp [window,e]
    · simp [a]
  rw [left, ← parity]
  unfold doubled odds
  apply sum_congr rfl
  intro j hj
  by_cases a : j < 2*l
  · simp [a]
  · have e : ¬ j ≤ h := by omega
    simp [a,window,e]

#print axioms impossible

/-- The even case, written in the odd position parameter u.
The sign of m+2 tests the upper half, that of m-2 tests the lower half. -/
theorem even_impossible {m c d : ℕ} (hm : m%2=1) (hc : c < m)
    (parity : odds m (fun u => if 2*u < m ∧ m-2*u ≤ c then 1 else 0) = 0)
    (plus : odds m (fun u => if u ≤ d ∧ (m+2*u) % (2*m) ≤ c then 1 else 0) ≠ 0)
    (minus : odds m (fun u => if u ≤ d ∧ (3*m-2*u) % (2*m) ≤ c then 1 else 0) ≠ 0) :
    False := by
  have big : m ≤ 2*d := by
    by_contra small
    apply plus
    unfold odds
    apply sum_eq_zero
    intro u hu
    by_cases a : u ≤ d
    · have e := Nat.mod_eq_of_lt (show m+2*u < 2*m by omega)
      have f : ¬ m+2*u ≤ c := by omega
      simp [e,f]
    · simp [a]
  apply minus
  refine Eq.trans ?_ parity
  unfold odds
  apply sum_congr rfl
  intro u hu
  have um := mem_range.mp hu
  by_cases a : 2*u ≤ m
  · have e : (3*m-2*u) % (2*m) = m-2*u := by
      rw [show 3*m-2*u = m-2*u+2*m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have b : u ≤ d := by omega
    by_cases f : 2*u < m
    · simp only [b,e,f]
    · omega
  · have e := Nat.mod_eq_of_lt (show 3*m-2*u < 2*m by omega)
    have f : ¬ 3*m-2*u ≤ c := by omega
    have b : ¬ 2*u < m := by omega
    simp [b,e,f]

#print axioms even_impossible
end SquarefulFour
