import Mathlib.Data.Nat.Totient
import Mathlib.Order.Interval.Finset.Nat

/-! A finite Ramanujan parity check for the odd part of split-four.md.
The witness tables are hints only. Lean recomputes prime factors, gcds and
the interval count in the kernel. This file does not assert the arithmetic
implication from failure of a Lucas witness to equality of the parities.
Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.FiniteOdd
open Finset

/-- Radical, including each prime only once. -/
def rad (m : ℕ) := ∏ p ∈ m.primeFactors, p

/-- Parity of the Ramanujan recurrence on (a,4a]. -/
def bit (m a : ℕ) :=
  ((Ioc a (4*a)).filter fun i => Nat.gcd i m = m / rad m).card % 2

/-- Explicit trial division with fuel to keep kernel reduction structural. -/
private def trial (n k p : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => n)
    (fun _ f m => if n < m*m then n else if m ∣ n then m else f (m+1)) k p

private theorem trial_ok (n k p : ℕ) (hn : 2 ≤ n) (hp : 2 ≤ p)
    (lo : p ≤ n.minFac) (fuel : n ≤ k+p) : trial n k p = n.minFac := by
  induction k generalizing p with
  | zero =>
    change n = n.minFac
    have := Nat.minFac_le (n := n) (by omega)
    omega
  | succ k ih =>
    change (if n < p*p then n else if p ∣ n then p else trial n k (p+1)) = n.minFac
    split
    · next bound =>
      have pr : n.Prime := by
        by_contra h
        have t := (Nat.pow_le_pow_left lo 2).trans (Nat.minFac_sq_le_self (by omega) h)
        rw [pow_two] at t
        omega
      exact pr.minFac_eq.symm
    · split
      · next hit => exact Nat.le_antisymm lo (Nat.minFac_le_of_dvd hp hit)
      · next miss =>
        have ne : p ≠ n.minFac := fun h => miss (h.symm ▸ Nat.minFac_dvd n)
        exact ih _ (by omega) (by omega) (by omega)

private def fac (k n : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ f m => if m < 2 then [] else
      let t := trial m m 2
      t :: f (m/t)) k n

private theorem fac_ok (k n : ℕ) (fuel : n ≤ k) : fac k n = n.primeFactorsList := by
  induction k generalizing n with
  | zero => have : n = 0 := by omega
            rw [this, Nat.primeFactorsList_zero]; rfl
  | succ k ih =>
    change (if n < 2 then [] else trial n n 2 :: fac k (n / trial n n 2)) =
      n.primeFactorsList
    split
    · next h =>
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp
    · next h =>
      have pr := Nat.minFac_prime (n := n) (by omega)
      have lt := Nat.div_lt_self (n := n) (by omega) pr.one_lt
      rw [trial_ok n n 2 (by omega) le_rfl pr.two_le (by omega), ih _ (by omega)]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
      rw [Nat.primeFactorsList]

private def count (m t a k : ℕ) : ℕ :=
  Nat.rec 0 (fun i c => c + if Nat.gcd (a+i+1) m = t then 1 else 0) k

private theorem count_ok (m t a k : ℕ) :
    count m t a k = ((Ioc a (a+k)).filter fun i => Nat.gcd i m = t).card := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    change count m t a k + (if Nat.gcd (a+k+1) m = t then 1 else 0) =
      ((Ioc a (a+k+1)).filter fun i => Nat.gcd i m = t).card
    rw [ih, ← insert_Ioc_right_eq_Ioc_add_one (by omega : a ≤ a+k), filter_insert]
    have ne : a+k+1 ∉ (Ioc a (a+k)).filter (fun i => Nat.gcd i m = t) := by simp
    split
    · rw [card_insert_of_notMem ne]
    · rw [Nat.add_zero]

private def parity (m t a : ℕ) := count m t a (3*a) % 2

private theorem parity_ok (m a : ℕ) : parity m (m / rad m) a = bit m a := by
  unfold parity bit
  rw [count_ok, show a + 3*a = 4*a by omega]

private def check (d₀ n j : ℕ) : Bool :=
  let m := Nat.lcm d₀ n
  let d := m / n
  let t := m / ∏ p ∈ (fac m m).toFinset, p
  (1 < j) && (j < n) && (Nat.gcd j n == 1) && (parity m t (d*j) != parity m t d)

/-- A unit representative with a bit different from the bit at 1. -/
def Separated (d₀ n : ℕ) : Prop :=
  let m := Nat.lcm d₀ n
  let d := m / n
  ∃ j : ℕ, 1 < j ∧ j < n ∧ j.Coprime n ∧ bit m (d*j) ≠ bit m d

private theorem check_ok {d₀ n j : ℕ} (h : check d₀ n j = true) : Separated d₀ n := by
  let m := Nat.lcm d₀ n
  have hf : (∏ p ∈ (fac m m).toFinset, p) = rad m := by
    rw [fac_ok _ _ le_rfl]; rfl
  unfold check at h
  dsimp only at h
  rw [hf, parity_ok, parity_ok] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
  exact ⟨j, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

private def table1 : List ℕ :=
  [3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 2, 2, 4, 2,
   2, 2, 2, 2, 5, 2, 3, 5, 2, 2, 2]

private theorem verified1 : (List.range 29).all
    (fun i => check 1 (7+2*i) (table1[i]?.getD 0)) = true := by decide +kernel

private def table3 : List ℕ :=
  [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 4, 3, 3, 4, 2, 4, 4, 4,
   4, 2, 4, 2, 5, 5, 2, 5, 5, 6, 2, 2, 6, 7, 6, 7, 2, 3,
   7, 7, 7, 2, 8, 8, 5, 8, 2, 9, 2, 9, 9, 8, 9, 10, 10, 10,
   2, 2, 5, 2, 11, 3, 11, 11, 11, 3, 4, 12, 12, 13, 3, 3, 2, 13,
   13, 2, 3, 14, 14, 3, 14, 2, 14, 2, 2, 15, 11, 16, 15, 16, 16, 4,
   3, 4, 16, 17, 2, 17, 17, 17, 2, 4, 2, 4, 18, 19, 4, 2, 19, 6,
   19, 4, 19, 20, 2, 20, 4, 20, 20, 21, 22, 2, 3, 22, 21, 4, 2, 22,
   2, 2, 22, 6, 23, 23, 23, 2, 3, 24, 2, 24, 24, 2, 2, 2, 25, 25,
   6, 4, 3, 2, 26, 6, 26, 26, 26, 27, 2, 27, 2, 28, 3, 3, 28, 2,
   28, 2, 6, 29, 29, 2, 5, 2, 29, 30, 4, 30, 6, 2, 30, 2, 4, 7,
   31, 2, 2, 32, 7, 2, 32, 32, 32, 6, 2, 33, 3, 34, 7, 34, 2, 34,
   2, 7, 2, 35, 35, 2, 7, 35, 35, 36, 2, 3, 2, 14, 36, 37, 2, 8,
   37, 8, 37, 8, 38, 38, 2, 38, 3, 39, 4, 39, 39, 2, 39, 2, 40, 2,
   3, 2, 40, 2, 2, 9, 41, 41, 41, 2, 2, 2, 42, 43, 42, 9, 4, 43,
   2, 4, 9, 2, 44, 44, 44, 2, 2, 2, 2, 2, 9, 46, 2, 46, 46, 11,
   46, 2, 2, 2, 2, 47, 2, 4, 47, 11, 8, 48, 48, 49, 3, 49, 49, 2,
   2, 2, 49, 2, 50, 50, 3, 50, 50, 51, 2, 2, 51, 2, 2, 52, 2, 52,
   52, 4, 2, 11, 4, 2, 53, 53, 11, 2, 2, 54, 54, 2, 54, 2, 2, 55,
   11, 2, 55, 56, 4, 4, 2, 56, 2, 57, 13, 57, 2, 58, 57, 12, 58, 2,
   58, 2, 12, 2, 59, 59, 2, 2, 2, 60, 2, 2, 3, 61, 60, 2, 61, 3,
   61, 61, 2, 62, 2, 2, 62, 4, 62, 13, 2, 2, 63, 64, 13, 64, 4, 64,
   2, 2, 2, 65, 65, 65, 3, 2, 2, 2, 4, 14, 66, 67, 2, 2, 2, 67,
   2, 2, 2, 4, 68, 68, 68, 68, 14, 2, 2, 69, 69, 2, 69, 70, 70, 2,
   14, 4, 70, 3, 71, 2, 2, 71, 2, 72, 2, 72, 72, 2, 72, 16, 5, 2,
   2, 2, 3, 74, 74, 74, 74, 2, 74, 2, 7, 2, 16, 4, 5, 2, 2, 16,
   76, 2, 76, 2, 2, 2, 77, 77, 2, 3, 2, 78, 2, 79, 3, 79, 79, 79,
   2, 4, 79, 2, 80, 80, 16, 4, 2, 3, 2, 17, 81, 22, 81, 2, 2, 82,
   2, 2, 82, 17, 2, 2, 83, 83, 17, 84, 4, 2, 2, 2, 2, 85, 85, 85,
   2, 2, 85, 86, 4]

private theorem verified3 : (List.range 509).all
    (fun i => check 3 (7+2*i) (table3[i]?.getD 0)) = true := by decide +kernel


private theorem lookup {d₀ cap : ℕ} {table : List ℕ}
    (proof : (List.range cap).all
      (fun i => check d₀ (7 + 2*i) (table[i]?.getD 0)) = true)
    {N : ℕ} (odd : Odd N) (lo : 7 ≤ N) (hi : N ≤ 6 + 2*cap) : Separated d₀ N := by
  have mod2 := Nat.odd_iff.mp odd
  let i := (N - 7) / 2
  have mem : i ∈ List.range cap := List.mem_range.mpr (by unfold i; omega)
  have h := List.all_eq_true.mp proof i mem
  rw [show 7+2*i=N by unfold i; omega] at h
  exact check_ok h

theorem one {N : ℕ} (odd : Odd N) (lo : 7 ≤ N) (hi : N ≤ 64) : Separated 1 N :=
  lookup verified1 odd lo hi

theorem three {N : ℕ} (odd : Odd N) (lo : 7 ≤ N) (hi : N ≤ 1024) : Separated 3 N :=
  lookup verified3 odd lo hi

theorem finite_odd {D₀ N : ℕ} (odd : Odd N) (lo : 7 ≤ N)
    (bound : (D₀ = 1 ∧ N ≤ 64) ∨ (D₀ = 3 ∧ N ≤ 1024)) :
    ∃ j : ℕ, 1 < j ∧ j < N ∧ j.Coprime N ∧
      bit (Nat.lcm D₀ N) (Nat.lcm D₀ N / N * j) ≠ bit (Nat.lcm D₀ N) (Nat.lcm D₀ N / N) := by
  rcases bound with ⟨rfl, hi⟩ | ⟨rfl, hi⟩
  · exact one odd lo hi
  · exact three odd lo hi

#print axioms one
#print axioms three
#print axioms finite_odd

end FirstPrimes.FiniteOdd
