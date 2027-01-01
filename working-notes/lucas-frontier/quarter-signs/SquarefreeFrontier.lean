import OneSquare
import TripleTower
import Mathlib.Data.Nat.Squarefree

namespace Granville
open LayerPrimitive LucasCube LucasTwist
variable {P Q : ℤ} {n r m : ℕ} {s : List ℕ}
variable {p w : ℕ}

open Real OAI.NumberTheory.Lucas ExceptionAudit

/-- A purely index-based sufficient condition. No rank or character inputs. -/
theorem balancedSquarefree (hp : Admissible P Q) (hn : 12 < n) (sf : Squarefree n)
    (h : TwoOdd n) (even : Q%2=0) (non : Q%8 ≠ 0)
    (wide : ∀ r : ℕ, Nat.Prime r → r ∣ n → r*(r+1) < n) : HasWitness P Q n := by
  by_contra bad
  obtain ⟨r,⟨c,_,d,gt,e,_,_,u⟩,_⟩ := squarefreeScreen hp hn sf h even non bad
  have lo := (Nat.prime_def.mpr c.1).two_le
  have cap : d ≤ r+1 := by
    rcases u with v|v
    · exact (Nat.le_of_dvd (by omega : 0 < r-1) v).trans (by omega)
    · exact Nat.le_of_dvd (by omega) v
  apply (wide r (Nat.prime_def.mpr c.1) c.2.1).not_ge
  rw [e,mul_comm d]
  exact Nat.mul_le_mul_left _ cap

/-- Conditions for a surviving squarefree failure. Since each axis is
equivalent, one failed square test suffices to rule out the triple. -/
def Survivor (P Q : ℤ) (n : ℕ) : Prop :=
  (TwoOdd n → Q%2=0 → Q%8 ≠ 0 →
    ∃ r, ReturnAt P Q n r ∧ Matches r (if 2 ∣ n then 1+(Q:ZMod 8) else 1-(Q:ZMod 8))) ∧
  (P%2=1 → Q%8=5 ∨ Q%8=7 → ∀ p : ℕ, Nat.Prime p → p%12=5 ∨ p%12=7 →
    n ≠ 3*p ∧ n ≠ 6*p) ∧
  ∃ t, Adjust P Q n t ∧ ∀ (p : ℕ) (s : List ℕ), Nat.Prime p → 5 ≤ p →
    n = 1*LucasCube.rad (p::s) → Complete n (p::s) → (p::s).Nodup →
    ∃ a : ℤ, orient3 (t*face P Q p 1 s) = a^2

theorem survivor_iff (hp : Admissible P Q) (hn : 12 < n) (sf : Squarefree n) :
    Survivor P Q n ↔ ¬HasWitness P Q n := by
  constructor
  · rintro ⟨_,_,t,tc,all⟩
    obtain ⟨p,s,pr,big,en,cs,nd⟩ := axisExists hn sf
    exact (oneSquare hp hn sf pr big en cs nd tc).mpr (all p s pr big en cs nd)
  intro bad
  obtain ⟨t,tc,_⟩ := uniqueAdjust P Q hn
  refine ⟨fun h ev non => squarefreeScreen hp hn sf h ev non bad,?_,t,tc,?_⟩
  · intro op oq p pr cls
    have h := tripleTower hp pr cls op oq 1 (by decide)
    rw [pow_one] at h
    exact ⟨fun e => bad (e.symm ▸ h.1),fun e => bad (e.symm ▸ h.2)⟩
  · intro p s pr big en cs nd
    exact (oneSquare hp hn sf pr big en cs nd tc).mp bad

def Frontier (b : ℕ) : Prop :=
  ∀ n : ℕ, 30 < n → n < upperIndex b → ∀ P Q : ℤ, Admissible P Q →
    (lowerIndex b ≤ n → |(P:ℝ)| ≤ 2*exp (heightCap b n) ∧
      |(Q:ℝ)| ≤ exp (heightCap b n)^2) →
    (Squarefree n → ¬Survivor P Q n) ∧
    (n ∈ repeatedBases → ¬Obstruction n (last P Q n))

theorem aboveThirtyFrontier :
    (∀ P Q : ℤ, Admissible P Q → ∀ n : ℕ, 30 < n → HasWitness P Q n) ↔
      Frontier (digits (2^5800)) := by
  constructor
  · intro all n hn low P Q hp cap
    exact ⟨fun sf h => (survivor_iff hp (by omega) sf).mp h (all P Q hp n hn),
      fun rep => aboveThirty_iff.mp all n hn low (.inr rep) P Q hp cap⟩
  intro front
  apply aboveThirty_iff.mpr
  intro n hn low shape P Q hp cap
  have t := front n hn low P Q hp cap
  rcases shape with sf|rep
  · have h : HasWitness P Q n := by
      by_contra bad
      exact t.1 sf ((survivor_iff hp (by omega) sf).mpr bad)
    exact (exact_tests (admissibleCp hp) (by omega : 12 < n) (hp.2.2.2.2 n (by omega))).1.mp h
  · exact t.2 rep

#print axioms balancedSquarefree
#print axioms survivor_iff
#print axioms aboveThirtyFrontier
end Granville
