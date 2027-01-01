import FiniteFailures
import GranvilleScope
import ChallengeMatch
import OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc

open OAI.NumberTheory.Vojta.Unbounded

theorem checked_input : Independent.Unbounded.expected := sharp_higher_abc

namespace Granville

theorem section_seven : SectionSeven := seven_of_sharp checked_input

theorem eventual_simple :
    ∃ N : ℕ, ∀ P Q, Admissible P Q → ∀ n : ℕ, N ≤ n → NewPrime P Q n :=
  new_of_sharp checked_input

theorem eventual_odd :
    ∃ N : ℕ, ∀ P Q, Admissible P Q → ∀ n : ℕ, N ≤ n → LayerPrimitive.HasWitness P Q n :=
  odd_of_sharp checked_input

/-- The threshold is selected before the coefficients and before the roots. -/
theorem eventual_roots :
    ∃ N : ℕ, ∀ P Q : ℤ, P ≠ 0 → Q ≠ 0 → IsCoprime P Q →
      ∀ a b : ℂ, (P:ℂ) = a+b → (Q:ℂ) = a*b →
      (∀ i : ℕ, 0 < i → (a/b)^i ≠ 1) →
      ∀ n : ℕ, N ≤ n → NewPrime P Q n := by
  obtain ⟨N,H⟩ := eventual_simple
  exact ⟨N,fun P Q hp hq cop a b s p nt => H P Q (of_roots hp hq cop a b s p nt)⟩

/-- An existential finite set. This does not assert that the set is empty. -/
theorem finite_exceptions : Exceptions.Finite :=
  finite_of_sharp checked_input

#print axioms finite_exceptions
#print axioms OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc
#print axioms checked_input
#print axioms section_seven
#print axioms repeated_pair
#print axioms literal_counterexample
#print axioms eventual_simple
#print axioms eventual_odd
#print axioms eventual_roots
end Granville

