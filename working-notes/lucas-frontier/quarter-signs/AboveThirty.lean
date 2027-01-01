import MinimalIndices
import ExceptionWindow
import ExceptionAudit

noncomputable section
namespace Granville
open LayerPrimitive LucasContact ExceptionAudit LucasTwist Real
open OAI.NumberTheory.Lucas

theorem newOdd {P Q : ℤ} {n : ℕ} (h : NewPrime P Q n) : HasWitness P Q n := by
  obtain ⟨p,pr,_,_,d,f,u,v⟩ := h
  exact SimpleWitness.hasWitness ⟨p,Nat.prime_def.mp pr,d,f,u,v⟩

theorem oddTail (P Q : ℤ) (hp : Admissible P Q) (n : ℕ)
    (hn : upperIndex (digits (2^5800)) ≤ n) : HasWitness P Q n :=
  newOdd (sharpTail P Q hp n hn)

private lemma exactOdd {P Q : ℤ} {n : ℕ} (hp : Admissible P Q) (hn : 30 < n) :
    HasWitness P Q n ↔ ¬ Obstruction n (last P Q n) := by
  have cp : LucasDiscriminant.Coprime P Q := by
    intro p pr h k
    have z : _root_.Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr
      (by rw [Int.natAbs_natCast]; exact Nat.prime_def.mpr pr)
    exact z.not_isUnit (hp.2.2.1.isUnit_of_dvd' h k)
  exact (exact_tests cp (by omega : 12 < n) (hp.2.2.2.2 n (by omega))).1

/-- The exact remaining tests. Only the upper interval has an explicit
coefficient cap here. All the tests refer to the integer recurrence. -/
def Remaining (b : ℕ) : Prop :=
  ∀ n : ℕ, 30 < n → n < upperIndex b → (Squarefree n ∨ n ∈ repeatedBases) →
    ∀ P Q : ℤ, Admissible P Q →
    (lowerIndex b ≤ n → |(P:ℝ)| ≤ 2*exp (heightCap b n) ∧
      |(Q:ℝ)| ≤ exp (heightCap b n)^2) →
    ¬Obstruction n (last P Q n)

/-- No height conjecture or construction hypothesis appears on either side. -/
theorem aboveThirty_iff :
    (∀ P Q : ℤ, Admissible P Q → ∀ n : ℕ, 30 < n → HasWitness P Q n) ↔
      Remaining (digits (2^5800)) := by
  constructor
  · intro h n hn _ _ P Q hp _
    exact (exactOdd hp hn).mp (h P Q hp n hn)
  · intro tests P Q hp n hn
    by_contra bad
    obtain ⟨A,B,l,ab,small,_,_,fail⟩ := descendFailure hp hn bad
    have below := lt_of_not_ge (mt (oddTail A B ab l) fail)
    apply fail
    apply (exactOdd ab small.1).mpr
    apply tests l small.1 below (minimal_shape small) A B ab
    intro low
    exact (exceptionWindow ab rfl low (mt newOdd fail)).2

#print axioms oddTail
#print axioms aboveThirty_iff
end Granville
