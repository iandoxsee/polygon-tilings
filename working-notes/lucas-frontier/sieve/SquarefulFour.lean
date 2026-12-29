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
end SquarefulFour
