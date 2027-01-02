import Height27
import Audit27
import Admissible27
import CoefficientBox

namespace Granville.FiniteLucas
open LayerPrimitive ExceptionAudit RationalTriple

def goal : Prop :=
  ∀ P Q : ℤ, Admissible P Q → ∀ n : ℕ, 30 < n → HasWitness P Q n

def interval (m : ℕ) : Finset ℤ := Finset.Icc (-(m:ℤ)) (m:ℤ)

def nonsquare (m : ℕ) : Prop := m ≠ m.sqrt * m.sqrt
instance (m : ℕ) : Decidable (nonsquare m) := by unfold nonsquare; infer_instance

def checks (L : ℕ) : Prop :=
  ∀ n ∈ Finset.Ico 31 L, ∀ P ∈ interval (2*volume n),
    ∀ Q ∈ interval (volume n^2), Admissible P Q →
      nonsquare (Audit27.clean n (last P Q n))

instance (L : ℕ) : Decidable (checks L) := by unfold checks; infer_instance

theorem test {P Q : ℤ} {n : ℕ} (hp : Admissible P Q) (hn : 30 < n) :
    HasWitness P Q n ↔ nonsquare (Audit27.clean n (last P Q n)) := by
  rw [Audit27.clean_iff hp (by omega)]
  generalize Audit27.clean n (last P Q n) = m
  constructor
  · exact fun h e => h ⟨_, e⟩
  · rintro h ⟨x,rfl⟩
    apply h
    rw [Nat.sqrt_eq]

private theorem inside {z : ℤ} {m : ℕ} (h : z.natAbs ≤ m) : z ∈ interval m := by
  rw [interval,Finset.mem_Icc]
  omega

theorem failed_inside {P Q : ℤ} {n : ℕ} (hp : Admissible P Q)
    (hn : 30 < n) (hf : ¬HasWitness P Q n) :
    n < Height27.threshold PriceReview.base ∧
    P.natAbs ≤ 2*volume n ∧ Q.natAbs ≤ volume n^2 :=
  ⟨lt_of_not_ge fun hi => hf (Height27.oddTail P Q hp n hi), coefficients hp hn hf⟩

theorem iff_checks (L : ℕ)
    (tail : ∀ P Q : ℤ, Admissible P Q → ∀ n : ℕ, L ≤ n → HasWitness P Q n) :
    goal ↔ checks L := by
  constructor
  · intro g n hn P _ Q _ hp
    have h : 30 < n := (Finset.mem_Ico.mp hn).1
    exact (test hp h).mp (g P Q hp n h)
  · intro check P Q hp n hn
    by_contra hf
    have lo := lt_of_not_ge fun hi => hf (tail P Q hp n hi)
    obtain ⟨p,q⟩ := coefficients hp hn hf
    exact hf ((test hp hn).mpr
      (check n (Finset.mem_Ico.mpr ⟨hn,lo⟩) P (inside p) Q (inside q) hp))

theorem sharp : goal ↔ checks (Height27.threshold PriceReview.base) :=
  iff_checks _ Height27.oddTail

/-- A coarser integer-only cutoff avoids computing real ceilings. -/
def integerLimit : ℕ := upperIndex (OAI.NumberTheory.Lucas.digits (2^5800))

theorem finite : goal ↔ checks integerLimit := iff_checks _ Granville.oddTail

def answer : Bool := decide (checks integerLimit)

theorem correct : answer = true ↔ goal := by
  exact (decide_eq_true_iff (p := checks integerLimit)).trans finite.symm

#print axioms failed_inside
#print axioms sharp
#print axioms finite
#print axioms correct
end Granville.FiniteLucas
