import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A lower bound for the largest absolute orbit bias.
The sum of squares identity and the two Cauchy bounds are inputs.
Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.OrbitBias

/-- R is the sum of squared biases on the ub nonzero vectors.
A is the sum of the squared weights on at most min(u,w) orbits.
Adding two lower estimates with nonnegative coefficients gives the
constant 1 in the bound 1/(wb), without a case split. -/
theorem mass {R A u w b : ℝ} (hb : 0 < b) (hw : 0 < w) (hwb : 1 ≤ w*b)
    (hid : b*R = (1+u*b)*A-b) (huA : 1 ≤ u*A) (hwA : 1 ≤ w*A) :
    u*b ≤ (w*b)^2*R := by
  have h₁ : 1 ≤ w*b*R := by
    rw [mul_assoc, hid]
    nlinarith only [hwA, mul_le_mul_of_nonneg_left huA (mul_pos hw hb).le]
  have h₂ : 1+(u-w)*b ≤ w*b*R := by
    have hu : 0 ≤ u := by
      have ha : 0 < A := pos_of_mul_pos_right (by linarith : 0 < w*A) hw.le
      exact (pos_of_mul_pos_left (by linarith : 0 < u*A) ha.le).le
    rw [mul_assoc, hid]
    nlinarith only [mul_le_mul_of_nonneg_left hwA (show 0 ≤ 1+u*b by
      linarith [mul_nonneg hu hb.le])]
  nlinarith only [h₂, mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hwb)]

/-- Use the finite set s of nonzero vectors. The count is N-1 = ub.
No bound on the number of orbits is required beyond the two estimates. -/
theorem bias {ι : Type*} (s : Finset ι) (M : ι → ℝ)
    {A u w b : ℝ} (hu : 0 < u) (hb : 0 < b) (hw : 0 < w) (hwb : 1 ≤ w*b)
    (hc : (s.card : ℝ) = u*b)
    (hid : b*(∑ i ∈ s, M i ^ 2) = (1+u*b)*A-b)
    (huA : 1 ≤ u*A) (hwA : 1 ≤ w*A) :
    ∃ i ∈ s, 1/(w*b) ≤ |M i| := by
  have hpos : 0 < w*b := mul_pos hw hb
  have hs : s.Nonempty := Finset.card_pos.mp (by
    have h : (0:ℝ) < s.card := hc.symm ▸ mul_pos hu hb
    exact_mod_cast h)
  by_contra! h
  have low : (∑ i ∈ s, (w*b)^2 * M i ^ 2) < ∑ _i ∈ s, (1:ℝ) := by
    apply Finset.sum_lt_sum_of_nonempty hs
    intro i hi
    have hl : |M i| * (w*b) < 1 := (lt_div_iff₀ hpos).mp (h i hi)
    have hn := mul_nonneg (abs_nonneg (M i)) hpos.le
    rw [← sq_abs (M i)]
    nlinarith only [mul_lt_mul_of_pos_right hl (show 0 < 1 + |M i| * (w*b) by linarith)]
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one, hc] at low
  exact (not_lt.mpr (mass hb hw hwb hid huA hwA)) low

#print axioms mass
#print axioms bias

end FirstPrimes.OrbitBias
