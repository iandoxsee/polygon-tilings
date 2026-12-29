import FirstPrimes.Unrestricted

/- Independently state the target in the conventional sign convention. -/
namespace ReaderCheck

def seq (P Q : ℤ) : ℕ → ℤ
| 0 => 0
| 1 => 1
| n+2 => P * seq P Q (n+1) - Q * seq P Q n

theorem new_prime (P Q : ℤ) (h : Int.gcd P Q = 1)
    (hp : Odd P) (hq : Odd Q) (d : P^2 - 4*Q > 0)
    (n : ℕ) (hn : 13 ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ ¬p ∣ (P^2-4*Q).natAbs ∧
      p ∣ (seq P Q n).natAbs ∧
      (∀ j : ℕ, 0 < j → j < n → ¬p ∣ (seq P Q j).natAbs) ∧
      Odd ((seq P Q n).natAbs.factorization p) := by
  have eq (j : ℕ) : seq P Q j = FirstPrimes.TargetEquivalence.W P Q j := by
    induction j using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more j a b => rw [seq,FirstPrimes.TargetEquivalence.W,a,b]
  obtain ⟨p,pr,away,rank,mult⟩ := FirstPrimes.Unrestricted.primitive_odd P Q h hp hq
    (by linarith) n hn
  simp only [eq]
  exact ⟨p, pr, away, (rank n).mpr (dvd_refl n),
    fun j hj lt div => (Nat.not_le.mpr lt) (Nat.le_of_dvd hj ((rank j).mp div)), mult⟩

#print axioms new_prime
#print axioms FirstPrimes.Unrestricted.primitive_odd
#print axioms FirstPrimes.Unrestricted.fibonacci
#print axioms FirstPrimes.Unrestricted.minus_target
end ReaderCheck
