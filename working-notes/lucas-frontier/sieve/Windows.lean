import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- The real cutoff has just one break on positive representatives. For odd i
the two blocks stay on opposite sides of the quarter mark. -/
namespace LucasWindows
open Finset

lemma low {x i q : ℕ} (hx : 0 < x) (hi : 0 < i)
    (h : 4 * (i*x) < q) : 0 < (i*x)%q ∧ 4*((i*x)%q) < q := by
  rw [Nat.mod_eq_of_lt (show i*x < q by omega)]
  exact ⟨Nat.mul_pos hi hx,h⟩

lemma high {i q j : ℕ} (hi : i%2=1) (hq : q%2=1)
    (h : 4*(i*(j+1)) < q) :
    q < 4*((i*(q/2-j))%q) ∧ 2*((i*(q/2-j))%q) < q := by
  have qi : q=2*(q/2)+1 := by omega
  have ii : i=2*(i/2)+1 := by omega
  have he : i*(q/2) = q*(i/2) + q/2 - i/2 := by
    have h1 : i*(q/2)+i/2=q*(i/2)+q/2 := by
      calc
        _ = (2*(i/2)+1)*(q/2)+i/2 := by rw [← ii]
        _ = (2*(q/2)+1)*(i/2)+q/2 := by ring
        _ = _ := by rw [← qi]
    omega
  rw [Nat.mul_add, mul_one] at h
  have h2 : i*(q/2-j)=q*(i/2)+(q/2-i/2-i*j) := by
    rw [Nat.mul_sub, he]
    omega
  rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (show q/2-i/2-i*j < q by omega)]
  omega

-- Count an odd rectangle of ones by rows, then by columns.
lemma rectangle {I : Finset ℕ} {A : ℕ} (hA : A%2=1)
    (v : ℕ → ℕ → ZMod 2)
    (rows : ∀ j ∈ range A, ∑ i ∈ I, v i j = 1)
    (cols : ∀ i ∈ I, ∑ j ∈ range A, v i j = 0) : False := by
  have h : (∑ j ∈ range A, ∑ i ∈ I, v i j) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero cols
  rw [sum_congr rfl rows, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  have hh := congrArg ZMod.val h
  simp [ZMod.val_natCast, hA] at hh

-- Block locations and cancellation suffice for any binary vector.
theorem obstruction (q b A : ℕ) (I : Finset ℕ) (B : ℕ → ZMod 2)
    (hA : A%2=1) (x y : ℕ → ℕ)
    (lo : ∀ i ∈ I, ∀ j ∈ range A, 4*((i*x j)%q) < q)
    (hi : ∀ i ∈ I, ∀ j ∈ range A, q < 4*((i*y j)%q))
    (row : ∀ j ∈ range A, (∑ i ∈ I, B ((i*x j)%q)) = 1 ∧
                           (∑ i ∈ I, B ((i*y j)%q)) = 1)
    (pre : ∀ i ∈ I, (∀ j ∈ range A, (i*x j)%q ≤ b) →
                  ∑ j ∈ range A, B ((i*x j)%q) = 0)
    (post : ∀ i ∈ I, (∀ j ∈ range A, b < (i*y j)%q) →
                  ∑ j ∈ range A, B ((i*y j)%q) = 0) : False := by
  by_cases h : q ≤ 4*b
  · apply rectangle (I := I) hA (fun i j => B ((i*x j)%q)) (fun j hj => (row j hj).1)
    intro i hI
    apply pre i hI
    intro j hj
    have := lo i hI j hj
    omega
  · apply rectangle (I := I) hA (fun i j => B ((i*y j)%q)) (fun j hj => (row j hj).2)
    intro i hI
    apply post i hI
    intro j hj
    have := hi i hI j hj
    omega
end LucasWindows
#print axioms LucasWindows.low
#print axioms LucasWindows.high
#print axioms LucasWindows.obstruction

namespace LucasWindows
open Finset
/- A run of zeros followed by one gives a triangular minor among shifts.
   Here the row order is reversed. -/
theorem shifts {f : ℕ → ZMod 2} {d : ℕ} (zero : ∀ j < d, f j = 0) (last : f d = 1)
    (c : ℕ → ZMod 2)
    (sum : ∀ j ≤ d, ∑ i ∈ range (d+1), c i * f (d-j+i) = 0) :
    ∀ i ≤ d, c i = 0 := by
  suffices ∀ n ≤ d, c (d-n) = 0 from fun i hi => by
    simpa [Nat.sub_sub_self hi] using this (d-i) (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have r := sum (d-n) (by omega)
    rw [sum_eq_single (d-n)] at r
    · rwa [show d-(d-n)+(d-n)=d by omega, last, mul_one] at r
    · intro i hI ne
      have h := mem_range.mp hI
      by_cases hlt : i < d-n
      · rw [zero _ (by omega), mul_zero]
      · have hc := ih (d-i) (by omega) (by omega)
        rw [Nat.sub_sub_self (by omega : i ≤ d)] at hc
        rw [hc,zero_mul]
    · intro h
      exact (h (mem_range.mpr (by omega))).elim
end LucasWindows
#print axioms LucasWindows.shifts
