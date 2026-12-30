import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Folding complete periods without a squarefree assumption.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.Spacing
open Finset
variable {K : Type*} [Field K] [CharP K 2] {d : ℕ}

def foldCut (d k : ℕ) := min (k%d) (d-1-k%d)
def gridSum (f : ℕ → K) (k : ℕ) := ∑ j ∈ range k, f (j+1)

theorem prefixFold (odd : Odd d) (f : ℕ → K) (zero : f 0 = 0)
    (per : ∀ i, f i = f (i%d)) (rev : ∀ i, i ≤ d → f i = f (d-i)) (k : ℕ) :
    gridSum f k = gridSum f (foldCut d k) := by
  have hd := odd.pos
  have od := Nat.odd_iff.mp odd
  have step (i : ℕ) : gridSum f (i+1) = gridSum f i + f (i+1) := sum_range_succ _ _
  induction k with
  | zero => simp [foldCut]
  | succ k ih =>
    rw [step, ih, per (k+1), ← Nat.mod_add_mod]
    have hm := Nat.mod_lt k hd
    by_cases last : k%d + 1 = d
    · have h0 : foldCut d k = 0 := by unfold foldCut; omega
      have h1 : foldCut d (k+1) = 0 := by
        unfold foldCut
        rw [← Nat.mod_add_mod,last,Nat.mod_self]
        simp
      rw [h0,h1,last,Nat.mod_self,zero,add_zero]
    have lt : k%d + 1 < d := by omega
    rw [Nat.mod_eq_of_lt lt]
    have h1 : foldCut d (k+1) = min (k%d+1) (d-1-(k%d+1)) := by
      unfold foldCut
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt lt]
    rw [h1]
    unfold foldCut
    by_cases low : 2*(k%d+1) < d
    · rw [min_eq_left (by omega),min_eq_left (by omega),step]
    · rw [min_eq_right (by omega),min_eq_right (by omega)]
      have he : d-1-k%d = (d-1-(k%d+1))+1 := by omega
      rw [he, step, rev (k%d+1) lt.le,
        show d-(k%d+1) = d-1-(k%d+1)+1 by omega, add_assoc,
        CharTwo.add_self_eq_zero,add_zero]

end FirstPrimes.Spacing
