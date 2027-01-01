import TwoPlaceNorm

namespace Granville.OrbitParity
open Finset
variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
/-- Products across the two parity classes. These are the two
    relative traces to F4 under the trace-one hypothesis. -/
theorem nonzero (x y : K) (h : x+y=1) (e : x^2=y) (e' : y^2=x) : x*y ≠ 0 := by
  intro hz
  rcases mul_eq_zero.mp hz with hx|hy
  · simp [hx] at e
    simp [hx,← e] at h
  · simp [hy] at e'
    simp [hy,← e'] at h

/-- For odd lags (2j+1), the disjoint test on positions
    0,2,2j+1,2j+3 gives h(j+1)=h(j-1), with h(-1)=h(0). -/
theorem lags (h : ℕ → K)
    (first : h 0 + h 1 + h 0 + h 0 = 0)
    (step : ∀ i, h (i+1) + h (i+2) + h i + h (i+1) = 0) :
    ∀ j, h j = h 0 := by
  have two : (2:K) = 0 := CharP.cast_eq_zero K 2
  intro j
  induction j using Nat.twoStepInduction with
  | zero => rfl
  | one => linear_combination first - 2 * h 0 * two
  | more i ih _ => linear_combination step i - ih - (h (i+1)+h 0)*two

omit [CharP K 2] in
/-- Sum the cross terms by directed odd differences. Split the
    range into the short and long directions by reversing the index. -/
theorem cross (n : ℕ) (b : ℕ → K) (h : ℕ → K)
    (split : ∀ i < n, h i = b i + b (2*n-1-i)) :
    ∑ i ∈ range (2*n), b i = ∑ i ∈ range n, h i := by
  rw [two_mul, sum_range_add]
  conv_lhs => rhs; rw [← sum_range_reflect]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have lt := mem_range.mp hi
  rw [split i lt, show 2*n-1-i = n+(n-1-i) by omega]

theorem obstruction (q : ℕ) (x y : K) (h : ℕ → K)
    (tr : x+y=1) (e : x^2=y) (e' : y^2=x)
    (count : x*y = ∑ i ∈ range (2*q), h i)
    (first : h 0 + h 1 + h 0 + h 0 = 0)
    (step : ∀ i, h (i+1) + h (i+2) + h i + h (i+1) = 0) : False := by
  have two : (2:K) = 0 := CharP.cast_eq_zero K 2
  apply nonzero x y tr e e'
  rw [count, sum_congr rfl (fun i _ => lags h first step i)]
  simp [nsmul_eq_mul,two]

#print axioms nonzero
#print axioms lags
#print axioms cross
#print axioms obstruction
end Granville.OrbitParity
