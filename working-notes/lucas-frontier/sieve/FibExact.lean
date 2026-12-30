import FirstPrimes.Unrestricted

/-! Exact positive indices for the strict Fibonacci witness.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.FibExact
open FirstPrimes.Lucas FirstPrimes.LucasTarget FirstPrimes.TargetEquivalence

def HasWitness (n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ¬p ∣ 5 ∧
    (∀ j : ℕ, p ∣ Nat.fib j ↔ n ∣ j) ∧ Odd ((Nat.fib n).factorization p)

theorem fromLucas (n : ℕ) (hn : 0 < n) (h : ∃ p, OddAt 1 1 p n) :
    HasWitness n := by
  obtain ⟨p,hp⟩ := h
  have e := (rank_iff fib_params hn).mp hp
  unfold RankForm at e
  norm_num only [one_pow, mul_one, show (1:ℤ)+4=5 by decide, show (5:ℤ).natAbs=5 by decide] at e
  simp only [FibProducts.U_fib, Int.natAbs_natCast] at e
  exact ⟨p,e⟩

private theorem small (n p : ℕ)
    (t : p.Prime ∧ ¬ (p:ℤ) ∣ (1:ℤ)^2+4*1 ∧ (p:ℤ) ∣ U (1:ℤ) 1 n ∧
      ¬ (p:ℤ)^2 ∣ U (1:ℤ) 1 n ∧ ∀ i ∈ Finset.Ico 1 n, ¬ (p:ℤ) ∣ U (1:ℤ) 1 i) :
    ∃ p, OddAt 1 1 p n := by
  obtain ⟨pr,disc,d,nd,old⟩ := t
  exact ⟨p,⟨pr,disc,d,fun i hi h => old i (Finset.mem_Ico.mpr ⟨hi,h⟩)⟩,
    0,by simpa using d,nd⟩

theorem exactIndices (n : ℕ) (pos : 0 < n) :
    HasWitness n ↔ n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 5 ∧ n ≠ 6 ∧ n ≠ 12 := by
  constructor
  · rintro ⟨p,hp,hd,rank,_⟩
    have d := (rank n).mpr dvd_rfl
    have ne := hp.ne_one
    refine ⟨?_,?_,?_,?_,?_⟩
    · rintro rfl
      exact ne (Nat.eq_one_of_dvd_one d)
    · rintro rfl
      exact ne (Nat.eq_one_of_dvd_one d)
    · rintro rfl
      exact hd d
    · rintro rfl
      rw [show Nat.fib 6 = (Nat.fib 3)^3 by decide] at d
      exact (by decide : ¬6 ∣ 3) ((rank 3).mp (hp.dvd_of_dvd_pow d))
    · rintro rfl
      rw [show Nat.fib 12 = (Nat.fib 3^2 * Nat.fib 4)^2 by decide] at d
      rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow d) with h|h
      · exact (by decide : ¬12 ∣ 3) ((rank 3).mp (hp.dvd_of_dvd_pow h))
      · exact (by decide : ¬12 ∣ 4) ((rank 4).mp h)
  · intro h
    apply fromLucas n pos
    by_cases big : 13 ≤ n
    · exact Unrestricted.target 1 1 fib_params n big
    have cases : n = 3 ∨ n = 4 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact small 3 2 (by decide)
    · exact small 4 3 (by decide)
    · exact small 7 13 (by decide)
    · exact small 8 7 (by decide)
    · exact small 9 17 (by decide)
    · exact small 10 11 (by decide)
    · exact small 11 89 (by decide)

theorem squarefreeIndices (n : ℕ) (sf : Squarefree n) :
    HasWitness n ↔ n = 3 ∨ 7 ≤ n := by
  have no4 : ¬ 4 ∣ n := fun d => (by decide : ¬IsUnit (2:ℕ)) (sf 2 d)
  rw [exactIndices n (by omega)]
  omega

#print axioms exactIndices
#print axioms squarefreeIndices
end FirstPrimes.FibExact
