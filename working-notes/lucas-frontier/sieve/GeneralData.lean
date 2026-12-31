import SplitFamilies
import Mathlib.Data.Nat.Squarefree

/-! Coefficient decomposition and choice of an odd conductor.
The coefficient Q is positive and divisible by four but not by sixteen.
No restriction on the odd prime factors of Q or the index is required.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.GeneralData
open FirstPrimes.SplitFamilies

variable {Q : ℤ} {N D₀ : ℕ}

/-- Remove the even part of Q, then all square factors of its odd part.
The remaining integer D₀ is bounded by Q/4. -/
theorem shape_sharp (pos : 0 < Q) (four : 4 ∣ Q) (sixteen : ¬16 ∣ Q) :
    ∃ (D₀ : ℕ) (dbl : Bool) (u : ℤ), Odd u ∧ Odd D₀ ∧ Squarefree D₀ ∧
      4*D₀ ≤ Q.natAbs ∧ Q = parameter D₀ dbl u := by
  obtain ⟨dbl,t,odd,eq⟩ : ∃ (dbl : Bool) (t : ℕ), Odd t ∧
      Q = 4*(if dbl then 2 else 1)*(t:ℤ) := by
    by_cases eight : (8:ℤ) ∣ Q
    · refine ⟨true,(Q/8).toNat,?_,?_⟩
      · rw [Nat.odd_iff]; omega
      · simp only [if_true]; omega
    · refine ⟨false,(Q/4).toNat,?_,?_⟩
      · rw [Nat.odd_iff]; omega
      · simp only [Bool.false_eq_true,if_false]; omega
  obtain ⟨d,u,prod,sf⟩ := Nat.sq_mul_squarefree t
  have td := Nat.le_of_dvd odd.pos (show d ∣ t from ⟨u^2,by rw [← prod,mul_comm]⟩)
  have ⟨ou,od⟩ := Nat.odd_mul.mp (prod.symm ▸ odd : Odd (u^2*d))
  have hu := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).mp ou
  refine ⟨d,dbl,u,?_,od,sf,?_,?_⟩
  · rw [Int.odd_iff]
    rw [Nat.odd_iff] at hu
    omega
  · split at eq <;> omega
  · rw [eq, ← prod, parameter]
    push_cast
    ring

theorem shape (pos : 0 < Q) (four : 4 ∣ Q) (sixteen : ¬16 ∣ Q) :
    ∃ (D₀ : ℕ) (dbl : Bool) (u : ℤ), Odd u ∧ Odd D₀ ∧ Squarefree D₀ ∧
      D₀ ≤ Q.natAbs ∧ Q = parameter D₀ dbl u := by
  obtain ⟨d,b,u,ou,od,sf,bound,eq⟩ := shape_sharp pos four sixteen
  exact ⟨d,b,u,ou,od,sf,by omega,eq⟩

/-- Removing the common part of a squarefree number leaves a factor
coprime to the whole of N, even when N has repeated prime factors. -/
theorem extra (on : Odd N) (sf : Squarefree D₀) :
    D₀ / N.gcd D₀ ∣ D₀ ∧ N.Coprime (D₀ / N.gcd D₀) ∧
      N.lcm D₀ = N*(D₀ / N.gcd D₀) := by
  refine ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _),?_,?_⟩
  · rw [Nat.gcd_comm]
    exact (Nat.coprime_div_gcd_of_squarefree sf on.pos.ne').symm
  · rw [Nat.lcm_eq_mul_div,Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _)]

/-- Use the least common multiple for N > 1. At N = 1 include the
factor three so the odd conductor is still nontrivial. -/
theorem levels (on : Odd N) (od : Odd D₀) (sf : Squarefree D₀) :
    ∃ M D : ℕ, D ∣ D₀ ∧ N.Coprime D ∧ Odd M ∧ 1 < M ∧ N ∣ M ∧ D₀ ∣ M ∧
      (1 < N → M = N*D) ∧ (N = 1 → 3 ∣ M ∧ M ≤ 3*D₀) := by
  obtain ⟨dvd,cop,eq⟩ := extra on sf
  by_cases e : N = 1
  · subst N
    have om := Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr
      ((by decide : Odd 3).mul od)).of_dvd_left (Nat.lcm_dvd_mul _ _))
    have d := Nat.dvd_lcm_left 3 D₀
    have lo := Nat.le_of_dvd om.pos d
    exact ⟨Nat.lcm 3 D₀,_,dvd,cop,om,by omega,one_dvd _,Nat.dvd_lcm_right _ _,
      fun h => (lt_irrefl _ h).elim,fun _ => ⟨d,Nat.le_of_dvd
        (Nat.mul_pos (by decide) od.pos) (Nat.lcm_dvd_mul _ _)⟩⟩
  have om := Nat.coprime_two_right.mp ((Nat.coprime_two_right.mpr
    (on.mul od)).of_dvd_left (Nat.lcm_dvd_mul _ _))
  have d := Nat.dvd_lcm_left N D₀
  have lo := Nat.le_of_dvd om.pos d
  exact ⟨N.lcm D₀,_,dvd,cop,om,by have := on.pos; omega,d,Nat.dvd_lcm_right _ _,
    fun _ => eq,fun h => (e h).elim⟩

#print axioms shape_sharp
#print axioms shape
#print axioms levels
end FirstPrimes.GeneralData
