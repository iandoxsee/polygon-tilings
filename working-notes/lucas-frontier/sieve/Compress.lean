import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

namespace LucasCompression
open Finset
lemma swapSum (S T : Finset ℕ) (f : ℕ → ℕ → ℕ) :
    ∑ j ∈ S, ∑ i ∈ T, f j i = ∑ i ∈ T, ∑ j ∈ S, f j i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s h ih => simp [sum_insert, h, sum_add_distrib, ih]
lemma splitCount (T : Finset ℕ) (b : ℕ) :
    (T.filter (fun x => b < x)).card + (T.filter (fun x => x ≤ b)).card = T.card := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a t h ih =>
    by_cases ha : b < a
    · simp [filter_insert, ha, Nat.not_le.mpr ha, h]
      omega
    · simp [filter_insert, ha, Nat.le_of_not_gt ha, h]
      omega
-- Any finite filter of positive positions up to the endpoint works.
-- Cutting at (iV-1)/r includes exact crossings, even without coprimality.
theorem thresholds (S : Finset ℕ) (k r V : ℕ) (hr : 0 < r) (hv : 0 < V)
    (bound : ∀ j ∈ S, j ≤ k) :
    ∑ j ∈ S, r*j/V =
      ∑ i ∈ range (r*k/V), (S.card - (S.filter (fun j => j ≤ ((i+1)*V-1)/r)).card) := by
  have crossing (j i : ℕ) :
      i < r*j/V ↔ ¬j ≤ ((i+1)*V-1)/r := by
    rw [← Nat.add_one_le_iff, Nat.le_div_iff_mul_le hv, Nat.le_div_iff_mul_le hr,
      Nat.mul_comm j r]
    have : 0 < (i+1)*V := Nat.mul_pos (Nat.succ_pos i) hv
    omega
  have expand (j : ℕ) (hj : j ∈ S) :
      r*j/V = ∑ i ∈ range (r*k/V), if i < r*j/V then 1 else 0 := by
    have sub : r*j/V ≤ r*k/V := Nat.div_le_div_right (Nat.mul_le_mul_left r (bound j hj))
    have eq : (range (r*k/V)).filter (fun i => i < r*j/V) = range (r*j/V) := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    rw [← sum_filter, eq]
    simp
  rw [sum_congr rfl expand, swapSum]
  apply sum_congr rfl
  intro i _
  simp_rw [crossing]
  rw [← sum_filter]
  simp
  have part := splitCount S (((i+1)*V-1)/r)
  omega

-- Each crossed boundary changes the parity by endpoint parity
-- plus the number of filtered positions already passed.
theorem parity (a b : ℕ) (h : b ≤ a) :
    (a-b)%2 = (a%2 + b%2)%2 := by omega

-- Characteristic-two multiplication by 1+s or 1+s^2, s^3=1.
-- The three pairs omit respectively coordinate 0, 1, or 2.
def pair (e : ℕ) (f : ℕ → Bool) := xor (f ((e+1)%3)) (f ((e+2)%3))
theorem rotate (e a : ℕ) (ha : a=1 ∨ a=2) (f : ℕ → Bool) :
    xor (pair e f) (pair (e+a) f) = pair (e+2*a) f := by
  unfold pair
  rcases ha with h|h <;> subst a <;>
    rcases (show e%3=0 ∨ e%3=1 ∨ e%3=2 by omega) with h|h|h <;>
    simp [Nat.add_mod, h, Bool.xor_comm, Bool.xor_left_comm]

#print axioms thresholds
#print axioms parity
#print axioms rotate
end LucasCompression
