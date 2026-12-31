import SignedCutoffs
import HighDigit
import HighDigitChecks
import HighDigitLimit

/-! Public statements. W is the recurrence with minus Q. The witness has
exact rank n, odd multiplicity and avoids the discriminant.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.CheckSigned
open TargetEquivalence SplitLucas SplitFamilies

variable {P Q v u : ℤ} {n d : ℕ}

/-- Negative second coefficient, with no condition on the sign of P. -/
theorem negative (neg : Q < 0) (four : 4 ∣ Q) (sixteen : ¬16 ∣ Q)
    (co : P.gcd Q = 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Witness P Q n := by
  obtain ⟨D,b,z,oz,od,sf,_,eq,_⟩ := NegData.shape neg four sixteen co
  exact ⟨GeneralFamilies.cutoff D, fun _ lo =>
    SignedCutoffs.negative neg four sixteen co od sf oz eq (.inr (.inl lo))⟩

/-- One eventual theorem for both signs of Q, allowing arbitrary indices. -/
theorem eventual (co : P.gcd Q = 1) (disc : 4*Q < P^2)
    (four : 4 ∣ Q) (sixteen : ¬16 ∣ Q) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ ℓ : ℕ, ℓ.Prime ∧ ¬ ℓ ∣ (P^2-4*Q).natAbs ∧
        (∀ j : ℕ, ℓ ∣ (W P Q j).natAbs ↔ n ∣ j) ∧
        Odd ((W P Q n).natAbs.factorization ℓ) := by
  rcases lt_trichotomy Q 0 with h|h|h
  · exact negative h four sixteen co
  · exact (sixteen (by rw [h]; exact dvd_zero _)).elim
  · obtain ⟨B,ok⟩ := GeneralFamilies.eventual h four sixteen
    exact ⟨B,ok P co disc⟩

/-- Positive squares Q=v² with dyadic valuation four or six. -/
theorem square_eventual (pos : 0 < v) (four : 4 ∣ v) (sixteen : ¬16 ∣ v)
    (co : P.gcd v = 1) (big : 2*v < |P|) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ ℓ : ℕ, ℓ.Prime ∧ ¬ ℓ ∣ (P^2-4*v^2).natAbs ∧
        (∀ j : ℕ, ℓ ∣ (W P (v^2) j).natAbs ↔ n ∣ j) ∧
        Odd ((W P (v^2) n).natAbs.factorization ℓ) := by
  have co' : |P|.gcd v = 1 := by
    rcases le_or_gt 0 P with h|h
    · rwa [abs_of_nonneg h]
    · simpa [abs_of_neg h] using co
  obtain ⟨D,b,z,oz,od,sf,_,eq,_⟩ := HighData.shape pos four sixteen co' big
  refine ⟨max 4 ((GeneralFamilies.cutoff D+1)/2),fun n lo => ?_⟩
  exact SignedCutoffs.square pos four sixteen co big od sf oz eq (by omega)
    (.inr (.inl (by omega)))

/-- A sufficiently large stride produces a witness at every index from 2. -/
theorem sampled (co : P.gcd Q = 1) (disc : 4*Q < P^2)
    (four : 4 ∣ Q) (sixteen : ¬16 ∣ Q) :
    ∃ B : ℕ, ∀ d : ℕ, B ≤ d → ∀ n : ℕ, 1 < n →
      Witness (HighDigit.traceAt P Q d) (Q^d) n := by
  obtain ⟨N,h⟩ := eventual co disc four sixteen
  refine ⟨max 1 ((N+1)/2),fun d hd n hn => HighDigit.sample (by omega) hn (h _ ?_)⟩
  have := Nat.mul_le_mul_left d (show 2 ≤ n from hn)
  omega

theorem example_square (lo : 7 ≤ n) : Witness 19 16 n := by
  change Witness 19 ((4:ℤ)^2) n
  exact SignedCutoffs.square (v:=4) (D₀:=3) (dbl:=false) (u:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) Nat.prime_three.prime.squarefree (by decide) (by decide)
    (by omega) (.inl ⟨.inr rfl,by change 13 ≤ 2*n; omega⟩)

theorem example_negative (lo : 13 ≤ n) : Witness 3 (-4) n :=
  SignedCutoffs.negative (D₀:=1) (dbl:=false) (u:=5)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) squarefree_one (by decide) (by decide)
    (.inl ⟨.inl rfl,lo⟩)

#print axioms eventual
#print axioms square_eventual
#print axioms sampled
#print axioms example_square
#print axioms example_negative
end FirstPrimes.CheckSigned
