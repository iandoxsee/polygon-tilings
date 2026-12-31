import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The operator step of dyadic-budget.md. In the application R is a
binary group algebra acting on one orbit at a time.
Ian Doxsee used Astra 6.3 extensively in the underlying research. -/
namespace FirstPrimes.DyadicBudget
variable {R ι : Type*} [CommRing R] [CharP R 2]

theorem forced_period (g : R) (t : ι → R) (s : Finset ι) (e : ι → ℕ)
    (k b : ℕ) (reach : ∀ i ∈ s, ∃ n : ℕ, t i ^ n = g ^ (2 ^ e i))
    (budget : k + ∑ i ∈ s, 2 ^ e i ≤ 2 ^ b) (F : R)
    (miss : ((g - 1)^k * ∏ i ∈ s, (t i - 1)) * F = 0) :
    g ^ (2 ^ b) * F = F := by
  have h : ∏ i ∈ s, (t i - 1) ∣ ∏ i ∈ s, (g - 1) ^ (2 ^ e i) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    obtain ⟨n, hn⟩ := reach i hi
    rw [sub_pow_char_pow, one_pow, ← hn]
    exact sub_one_dvd_pow_sub_one _ _
  rw [Finset.prod_pow_eq_pow_sum] at h
  have q := mul_dvd_mul (dvd_refl ((g - 1)^k)) h
  rw [← pow_add] at q
  have w := dvd_trans q (pow_dvd_pow _ budget)
  rw [sub_pow_char_pow, one_pow] at w
  obtain ⟨a, ha⟩ := w
  apply sub_eq_zero.mp
  have hw := congrArg (fun x => x * F) ha
  simp only [sub_mul, one_mul] at hw
  rw [hw, mul_comm _ a, mul_assoc, miss, mul_zero]

#print axioms forced_period
end FirstPrimes.DyadicBudget
