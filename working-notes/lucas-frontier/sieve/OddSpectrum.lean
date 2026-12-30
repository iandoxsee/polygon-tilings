import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Algebra.Ring.GeomSum

/-! The sign digit and the contradiction at one surviving character.
Ian Doxsee used Astra 6.3 extensively. Number field inputs remain on paper. -/
namespace FirstPrimes.OddSpectrum

/-- Parity of the coefficient in the difference of the two sums of even powers.
The hypotheses say that both a and q are odd. -/
theorem floorParity (a q r : ℕ) (ha : a % 2 = 1) (hq : q % 2 = 1) :
    ((a*r % q) % 2 + r % 2) % 2 = a*r / q % 2 := by
  have h := congrArg (fun z : ℕ => z % 2) (Nat.mod_add_div (a*r) q)
  dsimp at h
  rw [Nat.add_mod, Nat.mul_mod q, hq, one_mul, Nat.mul_mod a r 2, ha, one_mul] at h
  omega

variable {K : Type*} [Field K]

/-- Apply the difference polynomial to the geometric factor.
Minus and plus agree in the binary field. -/
theorem weighted (x A t : K) (j : ℕ) (l : Finset ℕ) (k : ℕ → ℕ)
    (hx : x ≠ 0) (ha : A ≠ 0) (ht : t ≠ 0)
    (hj : x^j ≠ 1) (hl : ∀ i ∈ l, x^(k i) ≠ 1) :
    A^2 * (x - 1) * (t * x * A * (∑ k ∈ Finset.range j, x^k) *
      ∏ i ∈ l, (x^(k i) - 1)) ≠ 0 := by
  have h1 : x ≠ 1 := by
    intro he
    exact hj (by rw [he, one_pow])
  have hg : (∑ k ∈ Finset.range j, x^k) ≠ 0 := by
    intro he
    have h := geom_sum_mul x j
    rw [he, zero_mul] at h
    exact hj (sub_eq_zero.mp h.symm)
  have hp : (∏ i ∈ l, (x^(k i) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (hl i hi)
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) (sub_ne_zero.mpr h1))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ht hx) ha) hg) hp)

#print axioms floorParity
#print axioms weighted

end FirstPrimes.OddSpectrum
