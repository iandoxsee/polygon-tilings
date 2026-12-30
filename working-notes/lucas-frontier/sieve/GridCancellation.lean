import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Tactic.Ring

/-! Cancellation of cyclic shifts over a commutative ring with two equal to zero.
Ian Doxsee used Astra 6.3 extensively in this project. -/
namespace FirstPrimes.CyclicGrid
variable {R : Type*} [CommRing R] {ι : Type*}

theorem binaryPower (two : (2 : R) = 0) (x : R) (k : ℕ) :
    (x-1)^(2^k) = x^(2^k)-1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, ih]
    generalize x^(2^k) = y
    calc
      (y-1)^2 = y^2-1 + 2*(1-y) := by ring
      _ = _ := by rw [two,zero_mul,add_zero]

theorem weight (two : (2 : R) = 0) (x : R) {k j : ℕ} (h : 2^k ∣ j) :
    (x-1)^(2^k) ∣ x^j-1 := by
  obtain ⟨m,rfl⟩ := h
  rw [binaryPower two, pow_mul]
  simpa using sub_dvd_pow_sub_pow (x^(2^k)) 1 m

theorem cancel (two : (2 : R) = 0) (x : R) (s : Finset ι)
    (w j : ι → ℕ) (k : ℕ) (order : x^(2^k) = 1)
    (div : ∀ i ∈ s, 2^(w i) ∣ j i) (bound : 2^k ≤ ∑ i ∈ s, 2^(w i)) :
    ∏ i ∈ s, (x^(j i)-1) = 0 := by
  have h := Finset.prod_dvd_prod_of_dvd (s := s)
    (fun i => (x-1)^(2^(w i))) (fun i => x^(j i)-1)
    (fun i hi => weight two x (div i hi))
  rw [Finset.prod_pow_eq_pow_sum] at h
  have h' := dvd_trans (pow_dvd_pow (x-1) bound) h
  rw [binaryPower two,order,sub_self,zero_dvd_iff] at h'
  exact h'

end FirstPrimes.CyclicGrid
#print axioms FirstPrimes.CyclicGrid.binaryPower
#print axioms FirstPrimes.CyclicGrid.weight
#print axioms FirstPrimes.CyclicGrid.cancel
