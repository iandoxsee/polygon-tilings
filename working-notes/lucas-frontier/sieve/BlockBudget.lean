import Mathlib.FieldTheory.Finite.Basic

/-! Joint multiplicative differences in the binary group algebra.
Ian Doxsee used Astra 6.3 extensively in this research. -/

namespace FirstPrimes.BlockBudget

variable {R M ι : Type*} [CommRing R] [CharP R 2] [AddCommGroup M] [Module R M]

/-- If the terminal half-turn detects a vector, so does any product of
differences dividing that half-turn. Each listed multiplier costs one
power of two and the unrestricted test costs one further difference. -/
theorem detects (J : M) (g : R) (s : Finset ι) (t : ι → R) (e : ι → ℕ) (b : ℕ)
    (power : ∀ i ∈ s, ∃ n : ℕ, t i ^ n = g ^ (2 ^ e i))
    (budget : 1 + ∑ i ∈ s, 2 ^ e i ≤ 2 ^ b)
    (reflection : (g ^ (2 ^ b) - 1) • J ≠ 0) :
    ((g - 1) * ∏ i ∈ s, (t i - 1)) • J ≠ 0 := by
  have dv : (∏ i ∈ s, (t i - 1)) ∣ (g - 1) ^ (∑ i ∈ s, 2 ^ e i) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_dvd_prod_of_dvd
    intro i hi
    obtain ⟨n,hn⟩ := power i hi
    rw [sub_pow_char_pow (p := 2), one_pow, ← hn]
    exact sub_one_dvd_pow_sub_one (t i) n
  have whole : ((g - 1) * ∏ i ∈ s, (t i - 1)) ∣ g ^ (2 ^ b) - 1 := by
    have h := pow_dvd_pow (g - 1) budget
    rw [pow_add,pow_one,sub_pow_char_pow (p := 2),one_pow] at h
    exact (mul_dvd_mul_left (g-1) dv).trans h
  intro hz
  obtain ⟨r,hr⟩ := whole
  apply reflection
  rw [hr,mul_comm _ r,mul_smul,hz,smul_zero]

#print axioms detects
end FirstPrimes.BlockBudget
