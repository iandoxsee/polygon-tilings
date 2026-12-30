import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A discrete Fejér bound for multiplicative signs.
The conclusion is written over the integers: M times the signed sum
is at least minus the group size. The stride is independent of M.
Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.SparseAverage
open Finset

variable {G : Type*} [Fintype G]

def corr (X : ℕ → G → ℤ) (i j : ℕ) : ℤ := ∑ g, X i g * X j g

/-- In M+1 sign rows there is a pair of correlation at least -1/M
after normalization. This is positivity of the sum of all correlations. -/
theorem simplex (M : ℕ) (hM : 0 < M) (X : ℕ → G → ℤ)
    (sign : ∀ i g, X i g * X i g = 1) :
    ∃ i j : ℕ, i < j ∧ j ≤ M ∧ -(Fintype.card G : ℤ) ≤ M * corr X i j := by
  by_contra! h
  let S := range (M+1)
  have mem (i : ℕ) (hi : i ∈ S) : i ≤ M := Nat.le_of_lt_succ (mem_range.mp hi)
  have neg (i : ℕ) (hi : i ∈ S) : (∑ j ∈ S, (M:ℤ) * corr X i j) < 0 := by
    have hc : (S.erase i).card = M := by
      rw [card_erase_of_mem hi,card_range,Nat.add_sub_cancel]
    have hn : (S.erase i).Nonempty := card_pos.mp (by rw [hc]; exact hM)
    have low : (∑ j ∈ S.erase i, (M:ℤ) * corr X i j) <
        ∑ _j ∈ S.erase i, -(Fintype.card G : ℤ) := by
      apply sum_lt_sum_of_nonempty hn
      intro j hj
      rcases mem_erase.mp hj with ⟨hne,hj'⟩
      rcases lt_or_gt_of_ne hne with hl|hl
      · have e : corr X i j = corr X j i := by
          unfold corr
          exact sum_congr rfl fun g _ => mul_comm _ _
        rw [e]
        exact h j i hl (mem i hi)
      · exact h i j hl (mem j hj')
    rw [sum_const,hc,nsmul_eq_mul] at low
    have diag : corr X i i = Fintype.card G := by simp [corr,sign]
    rw [← add_sum_erase S _ hi, diag]
    linarith
  have hs : S.Nonempty := ⟨0,mem_range.mpr (Nat.zero_lt_succ _)⟩
  have hneg : (∑ i ∈ S, ∑ j ∈ S, (M:ℤ) * corr X i j) < ∑ _i ∈ S, (0:ℤ) :=
    sum_lt_sum_of_nonempty hs neg
  rw [sum_const_zero] at hneg
  apply (not_lt.mpr _ hneg)
  simp_rw [corr,mul_sum]
  rw [sum_comm (s := S) (t := S)]
  have step (j : ℕ) : (∑ i ∈ S, ∑ g, (M:ℤ) * (X i g * X j g)) =
      ∑ g, ∑ i ∈ S, (M:ℤ) * (X i g * X j g) := sum_comm
  simp_rw [step]
  rw [sum_comm]
  apply sum_nonneg
  intro g _
  simp_rw [← mul_sum, ← sum_mul, ← mul_sum]
  exact mul_nonneg (Int.natCast_nonneg M) (mul_self_nonneg _)

variable [Group G]

def block (f : G → ℤ) (h : G) (n : ℕ) (g : G) : ℤ :=
  ∏ r ∈ range n, f (g*h^r)

omit [Fintype G] in
theorem prefix_sign (f : G → ℤ) (hf : ∀ g, f g * f g = 1)
    (h : G) (n : ℕ) (g : G) :
    block f h n g * block f h n g = 1 := by
  simp only [block, ← prod_mul_distrib,hf,prod_const_one]

omit [Fintype G] in
theorem prefix_split (f : G → ℤ) (h : G) (n m : ℕ) (g : G) :
    block f h (n+m) g = block f h n g * block f h m (g*h^n) := by
  simp only [block,prod_range_add,pow_add,mul_assoc]

theorem prefix_corr (f : G → ℤ) (hf : ∀ g, f g * f g = 1)
    (h : G) (n m : ℕ) :
    corr (block f h) n (n+m) = ∑ g, block f h m g := by
  unfold corr
  simp_rw [prefix_split f h n m, ← mul_assoc, prefix_sign f hf, one_mul]
  exact Equiv.sum_comp (Equiv.mulRight (h^n)) (block f h m)

/-- Correlations of the prefixes restrict the signed averages along
any arithmetic progression of lengths N, 2N, ..., MN. -/
theorem fejer (f : G → ℤ) (hf : ∀ g, f g * f g = 1)
    (h : G) (M N : ℕ) (hM : 0 < M) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ M ∧ -(Fintype.card G : ℤ) ≤
      (M:ℤ) * ∑ g, block f h (k*N) g := by
  obtain ⟨i,j,hi,hj,hc⟩ := simplex M hM (fun i => block f h (i*N))
    (fun i => prefix_sign f hf h (i*N))
  refine ⟨j-i,by omega,by omega,?_⟩
  change -(Fintype.card G : ℤ) ≤ (M:ℤ) * corr (block f h) (i*N) (j*N) at hc
  have e : j*N = i*N + (j-i)*N := by rw [← add_mul, Nat.add_sub_of_le hi.le]
  rw [e,prefix_corr f hf h] at hc
  exact hc

#print axioms simplex
#print axioms prefix_corr
#print axioms fejer
end FirstPrimes.SparseAverage
