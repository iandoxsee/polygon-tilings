import FirstPrimes.QuarterObstruction

/-! The integer and area estimates in §4 of six-symmetries.md.
The lifting of the walks and the geometric filling are hypotheses. -/
namespace BoundaryArea
open Finset

theorem cross_product {v a b x y : ℤ} (hv : 432 < v)
    (ha : |a| ≤ 6) (hb : |b| ≤ 6) (hx : |x| ≤ 6) (hy : |y| ≤ 6)
    (d : v ∣ a^2*y-b^2*x) : a^2*y = b^2*x := by
  have bound (m n : ℤ) (hm : |m| ≤ 6) (hn : |n| ≤ 6) : |m^2*n| ≤ 216 := by
    rw [abs_mul, abs_pow]
    calc
      _ ≤ (6:ℤ)^2 * 6 := by gcongr
      _ = _ := by norm_num
  have e := abs_sub (a^2*y) (b^2*x)
  have a' := bound _ _ ha hy
  have b' := bound _ _ hb hx
  apply sub_eq_zero.mp
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d
  rw [abs_le] at a' b'
  omega

theorem area {ι : Type*} (S : Finset ι) (i j f : ι → ℕ)
    {A : ℕ} (hi : ∑ k ∈ S, i k ≤ A) (hj : ∑ k ∈ S, j k ≤ A)
    (hf : ∀ k ∈ S, 4*f k ≤ i k * j k) :
    4 * ∑ k ∈ S, f k ≤ A^2 := by
  rw [mul_sum, sq]
  calc
    _ ≤ ∑ k ∈ S, i k * A := by
      apply sum_le_sum
      intro k hk
      exact le_trans (hf k hk) (Nat.mul_le_mul_left _ (le_trans
        (single_le_sum (f := j) (fun _ _ => Nat.zero_le _) hk) hj))
    _ ≤ A*A := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ hi

#print axioms cross_product
#print axioms area
end BoundaryArea
