import NormalClear
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Explicit coefficient bounds for the two unscaled polynomials using only
the finite segment through degree a+b. -/
namespace FirstPrimes.Normal
open Finset Matrix Polynomial
noncomputable section

theorem determinant_bound (k : ℕ) (M : Matrix (Fin k) (Fin k) ℚ) (H : ℚ) (hn : 0 ≤ H)
    (h : ∀ i j, |M i j| ≤ H) : |M.det| ≤ k.factorial * H^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [det_succ_row_zero]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_card_nsmul _ _ (H * (k.factorial * H^k)) ?_).trans
    · rw [card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.factorial_succ,Nat.cast_mul,pow_succ]
      exact le_of_eq (by ring)
    · intro j _
      dsimp only
      rw [abs_mul,abs_mul,abs_neg_one_pow,one_mul]
      exact mul_le_mul (h _ _) (ih _ (fun i l => h i.succ (j.succAbove l))) (abs_nonneg _) hn

theorem term_bound (f : Series) (H : ℚ) (m : ℕ) (h : ∀ i ≤ m, |PowerSeries.coeff i f| ≤ H)
    (i j : ℕ) (hi : i ≤ m) : |term f i j| ≤ H := by
  rw [term]
  split
  · exact h _ (by omega)
  · rw [abs_zero]
    exact (abs_nonneg _).trans (h 0 (Nat.zero_le _))

theorem B_bound (f : Series) (a b : ℕ) (H : ℚ)
    (h : ∀ i ≤ a+b, |PowerSeries.coeff i f| ≤ H) (j : ℕ) :
    |(B f a b).coeff j| ≤ b.factorial * H^b := by
  have hn := (abs_nonneg _).trans (h 0 (Nat.zero_le _))
  by_cases hj : j ≤ b
  · rw [B_coeff _ _ _ ⟨j,by omega⟩,signedMinor,abs_mul,abs_neg_one_pow,one_mul]
    apply determinant_bound _ _ _ hn
    intro i l
    apply term_bound f H _ h (a+1+(i:ℕ)) _
    omega
  · rw [coeff_eq_zero_of_natDegree_lt ((B_degree _ _ _).trans_lt (by omega)),abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hn _)

theorem A_bound (f : Series) (a b : ℕ) (H : ℚ)
    (h : ∀ i ≤ a+b, |PowerSeries.coeff i f| ≤ H) (k : ℕ) :
    |(A f a b).coeff k| ≤ (b+1).factorial * H^(b+1) := by
  have hn := (abs_nonneg _).trans (h 0 (Nat.zero_le _))
  rw [A,jet_coeff]
  by_cases hk : k ≤ a
  · rw [if_pos hk,convolution _ _ _ _ _ hk]
    apply (abs_sum_le_sum_abs _ _).trans
    apply (sum_le_card_nsmul _ _ ((b.factorial * H^b) * H) ?_).trans
    · rw [card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.factorial_succ,Nat.cast_mul,pow_succ]
      exact le_of_eq (by ring)
    · intro j _
      dsimp only
      rw [abs_mul]
      exact mul_le_mul (B_bound _ _ _ _ h _) (term_bound _ _ _ h _ _ (by omega))
        (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hn _))
  · rw [if_neg hk,abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hn _)

end
end FirstPrimes.Normal
#print axioms FirstPrimes.Normal.A_bound
#print axioms FirstPrimes.Normal.B_bound
