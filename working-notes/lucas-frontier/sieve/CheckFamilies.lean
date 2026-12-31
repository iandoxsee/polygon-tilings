import FourFamilies
import SquareRelations

/-! Restatement in terms of the literal minus-sign recurrence, without
using any lattice or final-factor vocabulary. Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.FourFamilies
open SplitLucas TargetEquivalence

/-- A single statement with the cutoffs attached to the coefficients.
The output includes both first occurrence and the exact rank law. -/
theorem all_four (P Q u : ℤ) (n : ℕ) (hu : Odd u)
    (co : P.gcd Q = 1) (real : P^2 > 4*Q)
    (family : ((Q = 4*u^2 ∨ Q = 12*u^2) ∧ 13 ≤ n) ∨
              ((Q = 8*u^2 ∨ Q = 24*u^2) ∧ 25 ≤ n)) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ¬ (ℓ : ℤ) ∣ (P^2-4*Q) ∧
      (ℓ : ℤ) ∣ W P Q n ∧
      (∀ j : ℕ, 0 < j → j < n → ¬ (ℓ : ℤ) ∣ W P Q j) ∧
      Odd ((W P Q n).natAbs.factorization ℓ) ∧
      (∀ j : ℕ, (ℓ : ℤ) ∣ W P Q j ↔ n ∣ j) := by
  have h : Witness P Q n := by
    rcases family with ⟨h|h,hn⟩|⟨h|h,hn⟩ <;> subst Q
    · exact four hu co real hn
    · exact twelve hu co real hn
    · exact eight hu co real hn
    · exact twentyFour hu co real hn
  obtain ⟨ℓ,pr,dis,rank,odd⟩ := h
  have r (j) : (ℓ : ℤ) ∣ W P Q j ↔ n ∣ j := (Int.natCast_dvd).trans (rank j)
  exact ⟨ℓ,pr,fun h => dis (Int.natCast_dvd.mp h),(r n).mpr dvd_rfl,
    fun j hj lt h => Nat.not_dvd_of_pos_of_lt hj lt ((r j).mp h),odd,r⟩

/-- No square relation ending at an index covered by the theorem. -/
theorem independent (P Q u : ℤ) (n : ℕ) (hu : Odd u)
    (co : P.gcd Q = 1) (real : P^2 > 4*Q)
    (family : ((Q = 4*u^2 ∨ Q = 12*u^2) ∧ 13 ≤ n) ∨
              ((Q = 8*u^2 ∨ Q = 24*u^2) ∧ 25 ≤ n))
    (s : Finset ℕ) (early : ∀ j ∈ s, 0 < j ∧ j < n) :
    ¬ IsSquare ((W P Q n).natAbs * ∏ j ∈ s, (W P Q j).natAbs) := by
  obtain ⟨ℓ,pr,dis,_,_,odd,rank⟩ := all_four P Q u n hu co real family
  have pos : 0 < n := by rcases family with h|h <;> omega
  have hp : P ≠ 0 := by
    have nonneg : 0 ≤ Q := by
      rcases family with ⟨h|h,_⟩|⟨h|h,_⟩ <;> rw [h] <;> positivity
    intro z
    rw [z,zero_pow (by decide : 2 ≠ 0)] at real
    omega
  exact SplitReturn.no_relation hp real pos
    ⟨ℓ,pr,mt Int.natCast_dvd.mpr dis,fun j => Int.natCast_dvd.symm.trans (rank j),odd⟩ s early

#print axioms all_four
#print axioms independent
end FirstPrimes.FourFamilies
