import PadeIntegral
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic

/-! Bounds for every coefficient, including those of the cleared pair. -/

namespace FirstPrimes.PadeDet
open Polynomial Finset
noncomputable section

theorem c_bound (k : ℕ) : |c k| ≤ 1 := by
  have nz : (0:ℚ)<4^k := by positivity
  apply (mul_le_mul_iff_right₀ nz).mp
  rw [mul_one,← abs_of_pos nz,← abs_mul,central,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos nz]
  have h := Nat.choose_le_two_pow (2*k) k
  rw [pow_mul,show (2:ℕ)^2=4 by decide] at h
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact_mod_cast h

theorem R_bound (a b j : ℕ) (hab : b ≤ a) (hj : j ≤ b) :
    |R (-1/2-a) j| ≤ |R (-((a+b:ℕ):ℚ)) j| := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ja : (j:ℚ)+1 ≤ a := by exact_mod_cast (show j+1 ≤ a by omega)
    have ub : (1:ℚ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
    rw [R_succ,R_succ,abs_mul,abs_mul]
    refine mul_le_mul (ih (by omega)) ?_ (abs_nonneg _) (abs_nonneg _)
    rw [Nat.cast_add,abs_of_nonpos (by linarith : -(1:ℚ)/2-a+j ≤ 0),
      abs_of_nonpos (by linarith : -((a:ℚ)+b)+j ≤ 0)]
    linarith

theorem B_choose (a b j : ℕ) (hab : b ≤ a) : |(B a b).coeff j| ≤ b.choose j := by
  rw [B,cut_coeff]
  by_cases h : j ≤ b
  · rw [if_pos h,abs_mul,abs_mul,abs_neg_one_pow,one_mul,
      abs_of_nonneg (Nat.cast_nonneg _),scale,abs_div]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      (div_le_one_of_le₀ (R_bound _ _ _ hab h) (abs_nonneg _))
  · rw [if_neg h,abs_zero]
    exact Nat.cast_nonneg _

theorem B_bound (a b j : ℕ) (hab : b ≤ a) : |(B a b).coeff j| ≤ (2:ℚ)^b := by
  apply (B_choose a b j hab).trans
  exact_mod_cast Nat.choose_le_two_pow b j

theorem A_bound (a b k : ℕ) (hab : b ≤ a) : |(A a b).coeff k| ≤ (2:ℚ)^b := by
  rw [A,cut_coeff]
  by_cases hk : k ≤ a
  · rw [if_pos hk,series_coeff _ _ _ hk]
    let S := range (k+1)
    let T := range (b+1)
    have h : (∑ j ∈ S, (b.choose j:ℚ)) = ∑ j ∈ S ∩ T, (b.choose j:ℚ) := by
      symm
      apply sum_subset inter_subset_left
      intro j hj hd
      have hbj : b<j := by
        simp only [S,T,mem_inter,mem_range] at hj hd
        omega
      rw [Nat.choose_eq_zero_of_lt hbj,Nat.cast_zero]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ j ∈ S, (b.choose j:ℚ) := by
        apply sum_le_sum
        intro j _
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (c_bound _)).trans (B_choose _ _ _ hab)
      _ = _ := h
      _ ≤ ∑ j ∈ T, (b.choose j:ℚ) := sum_le_sum_of_subset_of_nonneg
        inter_subset_right (fun _ _ _ => Nat.cast_nonneg _)
      _ = (2:ℚ)^b := by
        unfold T
        rw [← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
  · rw [if_neg hk,abs_zero]
    positivity

/-- Both normalized coefficients scale to integers of absolute value
at most 4^(a+b) (a+b)!, a direct factorial height bound. -/
theorem clear_bound (a b : ℕ) (x : ℚ) (hi : Whole ((multiplier a b:ℚ)*x))
    (h : |x| ≤ 2^b) :
    ∃ z : ℤ, (z:ℚ) = (multiplier a b:ℚ)*x ∧ |z| ≤ (4:ℤ)^(a+b)*(a+b).factorial := by
  obtain ⟨z,hz⟩ := hi
  refine ⟨z,hz,?_⟩
  have he : |(z:ℚ)| ≤ (4:ℚ)^(a+b)*(a+b).factorial := by
    rw [hz,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq
    unfold multiplier
    push_cast
    rw [pow_add,show (4:ℚ)^b=2^b*2^b by rw [← pow_add, ← two_mul,pow_mul];norm_num]
    ring
  exact_mod_cast he

theorem integer_pair (a b j : ℕ) (hab : b ≤ a) :
    ∃ u v : ℤ, (u:ℚ) = (multiplier a b:ℚ)*(A a b).coeff j ∧
      (v:ℚ) = (multiplier a b:ℚ)*(B a b).coeff j ∧
      |u| ≤ (4:ℤ)^(a+b)*(a+b).factorial ∧ |v| ≤ (4:ℤ)^(a+b)*(a+b).factorial := by
  obtain ⟨u,hu,ub⟩ := clear_bound _ _ _ (A_int _ _ _) (A_bound _ _ j hab)
  obtain ⟨v,hv,vb⟩ := clear_bound _ _ _ (B_int _ _ _) (B_bound _ _ j hab)
  exact ⟨u,v,hu,hv,ub,vb⟩

end
end FirstPrimes.PadeDet
#print axioms FirstPrimes.PadeDet.A_bound
#print axioms FirstPrimes.PadeDet.B_bound
#print axioms FirstPrimes.PadeDet.integer_pair
