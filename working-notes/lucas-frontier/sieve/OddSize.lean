import FourierFilter
import Mathlib.Data.Nat.Totient

/-! The size estimate after (7) in §5 of split-four.md.
The set of repeated primes is exactly the one in FourierFilter.lean.
Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.OddSize

open Finset FourierFilter

/-- A repeated prime contributes one binary choice in the filter.
    For a singleton, the inequality reduces to p ≤ (p - 1)². -/
theorem local_bound {p k : ℕ} (hp : 3 ≤ p) (hk : 1 ≤ k) :
    p ^ k * (if 2 ≤ k then 2 else 1) ^ 2 ≤ (p ^ (k - 1) * (p - 1)) ^ 2 := by
  by_cases h : 2 ≤ k
  · rw [if_pos h, mul_pow, ← pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
      (Nat.pow_le_pow_left (by omega) 2)
  · have eq : k = 1 := by omega
    rw [if_neg h, eq]
    simp only [pow_one, Nat.sub_self, pow_zero, one_mul, mul_one, pow_two]
    exact le_trans (show p ≤ 2 * (p - 1) by omega) (Nat.mul_le_mul_right _ (by omega))

/-- The square of the number of corners costs at most φ(N)² / N. -/
theorem odd_size {N : ℕ} (hN : Odd N) :
    N * (2 ^ (repeated N).card) ^ 2 ≤ (Nat.totient N) ^ 2 := by
  have hn : N ≠ 0 := by rintro rfl; exact hN.not_two_dvd_nat (dvd_zero 2)
  have fac : (∏ p ∈ N.primeFactors, p ^ N.factorization p) = N :=
    Nat.factorization_prod_pow_eq_self hn
  have corners : (2 : ℕ) ^ (repeated N).card =
      ∏ p ∈ N.primeFactors, if p^2 ∣ N then 2 else 1 := by
    rw [← prod_filter, prod_const]
    rfl
  rw [corners, Nat.totient_eq_prod_factorization hn, Nat.prod_factorization_eq_prod_primeFactors,
    ← prod_pow, ← prod_pow]
  nth_rw 1 [← fac]
  rw [← prod_mul_distrib]
  apply prod_le_prod'
  intro p hp
  obtain ⟨pr, dvd, _⟩ := Nat.mem_primeFactors.mp hp
  have ne : p ≠ 2 := fun eq => hN.not_two_dvd_nat (eq ▸ dvd)
  have lo : 3 ≤ p := by have := pr.two_le; omega
  have one : 1 ≤ N.factorization p :=
    (pr.pow_dvd_iff_le_factorization hn).mp (by simpa only [pow_one] using dvd)
  simp only [pr.pow_dvd_iff_le_factorization hn]
  exact local_bound lo one

/-- Cancel the common corner factor after squaring the degree bound. -/
theorem size_of_degree {N C : ℕ} (hN : Odd N)
    (deg : Nat.totient N ≤ C * 2 ^ (repeated N).card) : N ≤ C ^ 2 := by
  have bound := (odd_size hN).trans (Nat.pow_le_pow_left deg 2)
  rw [mul_pow C] at bound
  exact Nat.le_of_mul_le_mul_right bound (by positivity)

/-- The sharper form of (7) implies the explicit bound for the odd part. -/
theorem size_of_seven {N D : ℕ} (hN : Odd N)
    (seven : Nat.totient N ≤ 8 * 2 ^ (repeated N).card * ∑ d ∈ D.divisors, d) :
    N ≤ (8 * ∑ d ∈ D.divisors, d) ^ 2 := by
  apply size_of_degree hN
  rwa [mul_right_comm] at seven

/-- If D is a divisor of the fixed parameter D₀, the bound remains valid
    with D₀ on the right. -/
theorem fixed_size {N D D₀ : ℕ} (hN : Odd N) (hp : 0 < D₀) (hd : D ∣ D₀)
    (seven : Nat.totient N ≤ 8 * 2 ^ (repeated N).card * ∑ d ∈ D.divisors, d) :
    N ≤ (8 * ∑ d ∈ D₀.divisors, d) ^ 2 := by
  refine (size_of_seven hN seven).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 ?_) 2)
  exact sum_le_sum_of_subset (Nat.divisors_subset_of_dvd hp.ne' hd)

/-- Combine the polynomial degree bound and the two power-of-two estimates
    of §6. The case N = 1 also fits the leading constant 4. -/
theorem index_bound {a N D D₀ : ℕ} (hN : Odd N) (hp : 0 < D₀) (hd : D ∣ D₀)
    (seven : 1 < N → Nat.totient N ≤ 8 * 2 ^ (repeated N).card * ∑ d ∈ D.divisors, d)
    (large : 1 < N → 2 ^ a < 4 * N * D₀)
    (small : N = 1 → 2 ^ a < 36 * D₀) :
    2 ^ a * N < 4 * D₀ * (8 * ∑ d ∈ D₀.divisors, d) ^ 4 := by
  have pos : 0 < N := by
    apply Nat.pos_of_ne_zero
    rintro rfl
    exact hN.not_two_dvd_nat (dvd_zero 2)
  by_cases big : 1 < N
  · have h := fixed_size hN hp hd (seven big)
    calc
      _ < 4 * N * D₀ * N := Nat.mul_lt_mul_of_pos_right (large big) pos
      _ = 4 * D₀ * N ^ 2 := by ring
      _ ≤ 4 * D₀ * ((8 * ∑ d ∈ D₀.divisors, d) ^ 2) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
      _ = _ := by rw [← pow_mul]
  · have eq : N = 1 := by omega
    have one : 1 ≤ ∑ d ∈ D₀.divisors, d :=
      single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _)
        (Nat.one_mem_divisors.mpr hp.ne')
    rw [eq, mul_one]
    calc
      _ < 36 * D₀ := small eq
      _ = 4 * D₀ * 9 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((show 9 ≤ 8 ^ 4 by decide).trans
        (Nat.pow_le_pow_left (by omega) 4))

#print axioms local_bound
#print axioms odd_size
#print axioms size_of_degree
#print axioms size_of_seven
#print axioms fixed_size
#print axioms index_bound

end FirstPrimes.OddSize
