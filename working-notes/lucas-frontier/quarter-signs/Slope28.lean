import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import PhiTwelve
import Mathlib.Data.Nat.Sqrt

namespace Granville.Envelope
open Finset

private lemma localFactor (p : ℕ) (hp : Nat.Prime p) :
    p^6 ≤ (if p = 2 then 32 else 1) * (if p = 3 then 4 else 1) * p * (p-1)^6 := by
  by_cases h : p < 5
  · have := hp.two_le
    interval_cases p <;> first | decide | exact False.elim ((by decide : ¬ Nat.Prime 4) hp)
  rw [ite_eq_right (by omega : p ≠ 2),ite_eq_right (by omega : p ≠ 3),one_mul,one_mul]
  obtain ⟨x,hx⟩ : ∃ x, p = x+5 := ⟨p-5,by omega⟩
  rw [hx,show x+5-1=x+4 by omega]
  have g : (x+5)^5 ≤ (x+4)^6 := by
    rw [show (x+4)^6 = (x+5)^5 +
      (x^6 + 23*x^5 + 215*x^4 + 1030*x^3 + 2590*x^2 + 3019*x + 971) by ring]
    omega
  rw [show (x+5)^6 = (x+5)*(x+5)^5 by ring]
  exact Nat.mul_le_mul_left _ g

/-- One estimate for all factorizations, using the full totient product. -/
theorem sixth (n : ℕ) (hn : 0<n) : n^5 ≤ 128*n.totient^6 := by
  let S := n.primeFactors
  let A := ∏ p ∈ S, p
  let B := ∏ p ∈ S, (p-1)
  have h : (∏ p ∈ S, p^6) ≤ ∏ p ∈ S,
      (if p = 2 then 32 else 1) * (if p = 3 then 4 else 1) * p * (p-1)^6 := by
    exact prod_le_prod fun p hp => localFactor p (Nat.mem_primeFactors.mp hp).1
  simp only [prod_mul_distrib,prod_ite_eq',prod_pow] at h
  have q : A^6 ≤ 128 * A * B^6 := by
    apply h.trans
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_right
    split <;> split <;> decide
  have le : A ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have bp : 0 < B := prod_pos (fun i hi => Nat.sub_pos_of_lt (Nat.mem_primeFactors.mp hi).1.one_lt)
  have eq : n.totient * A = n * B := Nat.totient_mul_prod_primeFactors n
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n * B^6 from Nat.mul_pos hn (Nat.pow_pos bp))
  calc
    n^5 * (n*B^6) = (n*B)^6 := by ring
    _ = n.totient^6 * A^6 := by rw [←eq,mul_pow]
    _ ≤ n.totient^6 * (128 * n * B^6) :=
      Nat.mul_le_mul_left _ (q.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ le)))
    _ = _ := by ring

theorem largeSlope {n : ℕ} (hn : 10000 ≤ n) : 9*n.sqrt ≤ n.totient := by
  have s := Nat.sqrt_le' n
  have l : 128*9^6 ≤ n^2 := le_trans (by decide) (Nat.pow_le_pow_left hn 2)
  have r : 128 * (9*n.sqrt)^6 ≤ 128*n.totient^6 := calc
    _ = 128 * 9^6 * (n.sqrt^2)^3 := by ring
    _ ≤ n^2 * n^3 := Nat.mul_le_mul l (Nat.pow_le_pow_left s 3)
    _ = n^5 := by ring
    _ ≤ _ := sixth n (by omega)
  exact (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_left r (by decide))

theorem allSlope {n : ℕ} (hn : 30 < n) : 5*n.sqrt ≤ 3*n.totient := by
  by_cases h : 8 ≤ n.sqrt
  · have s := Nat.sqrt_le' n
    have l : 128 * 5^6 ≤ 3^6 * n^2 := by
      have v : 64 ≤ n := (Nat.le_sqrt'.mp h)
      exact le_trans (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v 2))
    have r : 128 * (5*n.sqrt)^6 ≤ 128*(3*n.totient)^6 := calc
      _ = 128 * 5^6 * (n.sqrt^2)^3 := by ring
      _ ≤ 3^6 * n^2 * n^3 := Nat.mul_le_mul l (Nat.pow_le_pow_left s 3)
      _ = 3^6 * n^5 := by ring
      _ ≤ 3^6 * (128*n.totient^6) := Nat.mul_le_mul_left _ (sixth n (by omega))
      _ = _ := by ring
    exact (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
      (Nat.le_of_mul_le_mul_left r (by decide))
  have := phiTwelve hn
  omega

#print axioms sixth
end Granville.Envelope
