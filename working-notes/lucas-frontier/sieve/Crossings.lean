import Mathlib.Data.Finset.Card

/- Final contradiction for the four slopes. The filter can be any finite set
   of positions in the lower half with the indicated parity conditions.
   Signed tests t = 1, -1, 1/2 are written without modular inverses. -/
namespace LucasCrossings

open Finset

def initial (U : Finset ℕ) (b : ℕ) := U.filter (fun j => j ≤ b)
def tail (U : Finset ℕ) (b : ℕ) := U.filter (fun j => b < j)
def count (U : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] := (U.filter P).card % 2

-- For odd s and 1 ≤ j ≤ s/2 the residues of -j, j and -j/2.
def negHalf (s j : ℕ) := if j%2=0 then s-j/2 else (s-j)/2

theorem obstruction (U : Finset ℕ) (s b d g : ℕ)
    (hs : s%2=1) (hu : ∀ j ∈ U, 0 < j ∧ 2*j < s)
    (hb : 2*b < s) (hd : 2*d < s) (hg : 2*d ≤ g)
    (he : (initial U b).card%2 = 0)
    (ht : count (tail U b) (fun j => j%2=0) = 0)
    (opposite : count (initial U b) (fun j => s-j ≤ d) ≠
      count (initial U b) (fun j => j ≤ d))
    (half : count (initial U b) (fun j => s-j ≤ d) ≠
      count (initial U b) (fun j => negHalf s j ≤ d))
    (pair : count (tail U b) (fun j => 2*j ≤ g ∧ (2*j)%2=1) ≠
      count (tail U b) (fun j => s-j ≤ g ∧ (s-j)%2=1)) : False := by
  have hzero : count (initial U b) (fun j => s-j ≤ d) = 0 := by
    have hempty : (initial U b).filter (fun j => s-j ≤ d) = ∅ := by
      ext j
      simp only [initial, mem_filter, notMem_empty, iff_false]
      omega
    rw [count, hempty]; rfl
  rw [hzero] at opposite half
  have hdb : d < b := by
    by_contra! h
    apply opposite
    have hall : (initial U b).filter (fun j => j ≤ d) = initial U b := by
      ext j
      simp only [initial, mem_filter]
      exact and_iff_left_of_imp (fun h1 => le_trans h1.2 h)
    rw [count, hall, he]
  have hgap : s-b ≤ 2*d := by
    by_contra! h
    apply half
    have hempty : (initial U b).filter (fun j => negHalf s j ≤ d) = ∅ := by
      ext j
      simp only [initial, mem_filter, notMem_empty, iff_false, negHalf]
      split <;> omega
    simp [count, hempty]
  have none : (tail U b).filter (fun j => 2*j ≤ g ∧ (2*j)%2=1) = ∅ := by
    ext j
    simp only [mem_filter, notMem_empty, iff_false]
    omega
  have allEven : (tail U b).filter (fun j => s-j ≤ g ∧ (s-j)%2=1) =
      (tail U b).filter (fun j => j%2=0) := by
    ext j
    simp only [tail, mem_filter]
    by_cases hj : j ∈ U
    · have := hu j hj
      simp only [hj, true_and]
      constructor <;> intro h <;> constructor <;> omega
    · simp [hj]
  unfold count at pair ht
  rw [none, allEven, ht] at pair
  simp at pair

end LucasCrossings
#print axioms LucasCrossings.obstruction

namespace LucasCrossings
open Finset

-- Odd positions between 0 and s. A hit at -1/2 needs s+j ≤ 2d.
-- The two quarter tests use s-j or s+j, divisible by 4.
theorem quarter_obstruction (U : Finset ℕ) (s d : ℕ)
    (hu : ∀ j ∈ U, 0 < j ∧ j < s)
    (hd : 2*d < s)
    (hclass : count U (fun j => j%4=s%4) = 0)
    (pos : count U (fun j => s+j ≤ 2*d) ≠
      count U (fun j => (s-j)%4=0 ∧ s-j ≤ 4*d))
    (neg : count U (fun j => s+j ≤ 2*d) ≠
      count U (fun j => (s+j)%4=0 ∧ s+j ≤ 4*d)) : False := by
  have half : U.filter (fun j => s+j ≤ 2*d) = ∅ := by
    ext j
    simp only [mem_filter, notMem_empty, iff_false]
    omega
  unfold count at *
  rw [half, card_empty, Nat.zero_mod] at pos neg
  by_cases h : 4*d < s
  · have empty : U.filter (fun j => (s+j)%4=0 ∧ s+j ≤ 4*d) = ∅ := by
      ext j
      simp only [mem_filter, notMem_empty, iff_false]
      omega
    exact neg (by rw [empty, card_empty, Nat.zero_mod])
  · have eq : U.filter (fun j => (s-j)%4=0 ∧ s-j ≤ 4*d) =
        U.filter (fun j => j%4=s%4) := by
      ext j
      simp only [mem_filter]
      by_cases hj : j ∈ U
      · have := hu j hj
        simp only [hj, true_and]
        omega
      · simp [hj]
    exact pos (by rw [eq,hclass])

end LucasCrossings
#print axioms LucasCrossings.quarter_obstruction
