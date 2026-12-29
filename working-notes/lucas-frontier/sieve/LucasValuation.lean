import CyclotomicValuation
import FirstPrimes.Recurrence

/-! Specialization of the two local valuation tests to the Lucas recurrence
U_{j+2} = P U_{j+1} - Q U_j. The project uses an additive coefficient,
so the second argument to U is -Q.

Take R to be the local ring at a prime over p in a field containing both
roots. A prime not dividing Q makes β invertible in this ring. We derive
the homogeneous cyclotomic identity from the integer divisor product and
the recurrence. No factorization in a residue field is assumed. -/

namespace FirstPrimes.CyclotomicValuation
open Polynomial Finset FirstPrimes.Lucas
variable {R : Type} [CommRing R] {α β x : R} {P Q : ℤ} {n p : ℕ}

theorem lucas_binet (hs : α + β = P) (ht : α * β = Q) (j : ℕ) :
    ((U P (-Q) j : ℤ) : R) * (α - β) = α ^ j - β ^ j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]
  | more i h k =>
    rw [U.eq_3, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_neg, add_mul,
      mul_assoc (P:R), mul_assoc (-(Q:R)), h, k, ← hs, ← ht, pow_succ α (i+1), pow_succ β (i+1),
      pow_succ α i, pow_succ β i]
    ring

variable [IsDomain R]

/-- A sequence of products over the positive divisors determines all
factors uniquely provided the products never vanish. -/
theorem unique_factors (f g : ℕ → R)
    (he : ∀ j : ℕ, 0 < j → ∏ d ∈ j.divisors, f d = ∏ d ∈ j.divisors, g d)
    (hnz : ∀ j : ℕ, 0 < j → ∏ d ∈ j.divisors, f d ≠ 0)
    (hn : 0 < n) : f n = g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have eq := he n hn
    have ne := hnz n hn
    have low : ∏ i ∈ n.properDivisors, f i = ∏ i ∈ n.properDivisors, g i := by
      apply prod_congr rfl
      intro i hi
      exact ih i (Nat.mem_properDivisors.mp hi).2 (Nat.pos_of_mem_properDivisors hi)
    rw [← Nat.cons_self_properDivisors hn.ne', prod_cons] at ne
    rw [← Nat.cons_self_properDivisors hn.ne', prod_cons, prod_cons, ← low] at eq
    exact mul_right_cancel₀ (mul_ne_zero_iff.mp ne).2 eq

variable [CharZero R] {B : ℕ → ℤ}

/-- The identification with the actual homogeneous cyclotomic factor.
This uses the product convention of FirstPrimes.CycloOrder.Factors. -/
theorem homogeneous (hs : α + β = P) (ht : α * β = Q) (hx : x * β = α)
    (ha : α ≠ β) (hun : ∀ j, 0 < j → U P (-Q) j ≠ 0)
    (hf : ∀ j, 0 < j → U P (-Q) j = ∏ d ∈ j.divisors.erase 1, B d)
    (hn : 1 < n) :
    (B n : R) = β ^ n.totient * eval x (cyclotomic n R) := by
  let f (j : ℕ) : R := if j = 1 then α - β else B j
  let g (j : ℕ) : R := β ^ j.totient * eval x (cyclotomic j R)
  have h1 (j : ℕ) (hj : 0 < j) :
      ∏ d ∈ j.divisors, f d = ((U P (-Q) j : ℤ) : R) * (α - β) := by
    have erase : ∏ d ∈ j.divisors.erase 1, f d =
        ∏ d ∈ j.divisors.erase 1, (B d : R) := by
      apply prod_congr rfl
      intro d hd
      simp [f, (mem_erase.mp hd).1]
    rw [← mul_prod_erase _ f (Nat.one_mem_divisors.mpr hj.ne'), erase, hf j hj,
      Int.cast_prod, mul_comm]
    simp [f]
  have h2 (j : ℕ) (hj : 0 < j) :
      ∏ d ∈ j.divisors, f d = ∏ d ∈ j.divisors, g d := by
    rw [h1 j hj, lucas_binet hs ht]
    unfold g
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, Nat.sum_totient, ← eval_prod,
      prod_cyclotomic_eq_X_pow_sub_one hj, eval_sub, eval_pow, eval_X, eval_one, ← hx,
      mul_pow]
    ring
  have nz (j : ℕ) (hj : 0 < j) : ∏ d ∈ j.divisors, f d ≠ 0 := by
    rw [h1 j hj]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (hun j hj)) (sub_ne_zero.mpr ha)
  simpa [f, g, hn.ne'] using unique_factors f g h2 nz (Nat.zero_lt_of_lt hn)

variable [IsLocalRing R] {I : Ideal R} [hi : I.IsMaximal]

/-- Lucas valuation dichotomy. The integer divisor product and the
existence of roots in a local domain are the input. The condition p∉I²
is needed only for p dividing the index. -/
theorem lucas_factor (hn : 1 < n) (hp : p.Prime) (hI : (p : R) ∈ I)
    (hq : ¬ (p : ℤ) ∣ Q) (hd : ¬ (p : ℤ) ∣ P ^ 2 - 4 * Q)
    (hs : α + β = P) (ht : α * β = Q)
    (hun : ∀ j, 0 < j → U P (-Q) j ≠ 0)
    (hf : ∀ j, 0 < j → U P (-Q) j = ∏ d ∈ j.divisors.erase 1, B d)
    (hit : (p : ℤ) ∣ B n) :
    (p ∣ n → Odd p → (p : R) ∉ I ^ 2 →
      (p : ℤ) ∣ U P (-Q) (n / p) ∧ ¬ (p : ℤ) ^ 2 ∣ B n) ∧
    (¬ p ∣ n →
      (∀ j, 0 < j → ((p : ℤ) ∣ U P (-Q) j ↔ n ∣ j)) ∧
      (∀ k : ℕ, (p : ℤ) ^ k ∣ B n ↔ (p : ℤ) ^ k ∣ U P (-Q) n)) := by
  have hb : β ∉ I := by
    intro e
    exact hq ((cast_mem hp hI _).mp (ht ▸ I.mul_mem_left α e))
  have ha : α - β ∉ I := by
    intro e
    apply hd
    rw [← cast_mem hp hI, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_ofNat,
      ← hs, ← ht, show (α + β) ^ 2 - 4 * (α * β) = (α - β)*(α - β) by ring]
    exact I.mul_mem_left _ e
  have diff : α ≠ β := sub_ne_zero.mp (fun h => ha (h.symm ▸ I.zero_mem))
  have unit : IsUnit β := by
    rw [IsLocalRing.eq_maximalIdeal hi, IsLocalRing.mem_maximalIdeal] at hb
    exact not_not.mp hb
  obtain ⟨b, h⟩ := unit.exists_left_inv
  have ratio : α * b * β = α := by rw [mul_assoc, h, mul_one]
  have homog := homogeneous hs ht ratio diff hun hf hn
  have hD : ∀ j : ℕ, 0 < j → (fun _ : ℕ => α - β) j ∉ I := fun _ _ => ha
  have hU := fun (j : ℕ) (_ : 0 < j) => lucas_binet hs ht j
  have hn0 := Nat.zero_lt_of_lt hn
  exact ⟨fun d o u => old_integer hn0 hp o d hI u hb ratio homog hD hU hit,
    fun d => new_integer hn0 hp d hI (Nat.cast_ne_zero.mpr hp.ne_zero) hb ratio homog hD hU hit⟩

#print axioms lucas_binet
#print axioms homogeneous
#print axioms lucas_factor
end FirstPrimes.CyclotomicValuation
