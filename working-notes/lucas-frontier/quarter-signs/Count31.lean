import Recovery31
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace Granville.Geometry31

/-- m i counts normalized pairs in the ith retained cut. D bounds the
total number of ordered, distinct pairs in common cuts. -/
theorem collisions {ι : Type} (s : Finset ι) (m : ι → ℝ) (D : ℝ)
    (h : ∑ i ∈ s, m i * (m i - 1) ≤ D) :
    (∑ i ∈ s, m i)^2 ≤ (s.card : ℝ) * (D + ∑ i ∈ s, m i) := by
  have hc := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) m
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  simp_rw [mul_sub, mul_one, ← sq] at h
  rw [Finset.sum_sub_distrib] at h
  exact sub_le_iff_le_add.mp h

theorem occupation {N M D : ℝ} (n : 0 ≤ N) (d : 0 ≤ D)
    (c : M^2 ≤ N * (D + M)) : M ≤ N + Real.sqrt (N*D) := by
  have u := Real.sq_sqrt (mul_nonneg n d)
  by_contra! h
  have v : Real.sqrt (N*D) < M - N := by linarith
  have z := mul_self_lt_mul_self (Real.sqrt_nonneg _) v
  have mn : N < M := by linarith [Real.sqrt_nonneg (N*D)]
  have nn := mul_nonneg n (sub_nonneg.mpr mn.le)
  nlinarith

#print axioms collisions
#print axioms occupation
end Granville.Geometry31
