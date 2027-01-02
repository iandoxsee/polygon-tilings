import Strong28
import Exact28
import AllIndices

namespace Granville.FiniteLucas
open LayerPrimitive ExceptionAudit RationalTriple OAI.NumberTheory.ABC

def testSimple (P Q : ℤ) (n : ℕ) : Prop :=
  ¬radical (U P Q n).natAbs ^ 2 ∣
    (P^2-4*Q).natAbs * old P Q n (factors n) * (U P Q n).natAbs

instance (P Q : ℤ) (n : ℕ) : Decidable (testSimple P Q n) := by
  unfold testSimple
  infer_instance

def simpleChecks (L : ℕ) : Prop :=
  ∀ n ∈ Finset.Ico 31 L, ∀ P ∈ interval (2*volume n),
    ∀ Q ∈ interval (volume n^2), Admissible P Q → testSimple P Q n

instance (L : ℕ) : Decidable (simpleChecks L) := by unfold simpleChecks; infer_instance

def simpleGoal : Prop :=
  ∀ P Q : ℤ, Admissible P Q → ∀ n : ℕ, 30 < n → NewPrime P Q n

theorem simple_test {P Q : ℤ} {n : ℕ} (hp : Admissible P Q) (hn : 30 < n) :
    NewPrime P Q n ↔ testSimple P Q n := by
  unfold testSimple
  rw [← exactU hp (by omega),not_not]

theorem simple_iff (L : ℕ)
    (tail : ∀ P Q : ℤ, Admissible P Q → ∀ n : ℕ, L ≤ n → NewPrime P Q n) :
    simpleGoal ↔ simpleChecks L := by
  constructor
  · intro h n hn P _ Q _ hp
    have k : 30 < n := (Finset.mem_Ico.mp hn).1
    exact (simple_test hp k).mp (h P Q hp n k)
  · intro h P Q hp n hn
    by_contra hf
    have l := lt_of_not_ge fun hi => hf (tail P Q hp n hi)
    obtain ⟨p,q⟩ := coefficients28 hp hn hf
    have i : P ∈ interval (2*volume n) := by rw [interval,Finset.mem_Icc]; omega
    have j : Q ∈ interval (volume n^2) := by rw [interval,Finset.mem_Icc]; omega
    exact hf ((simple_test hp hn).mpr (h n (Finset.mem_Ico.mpr ⟨hn,l⟩) P i Q j hp))

def simpleAnswer : Bool := decide (simpleChecks integerLimit)

theorem simple_correct : simpleAnswer = true ↔ simpleGoal :=
  (decide_eq_true_iff (p := simpleChecks integerLimit)).trans
    (simple_iff integerLimit Granville.sharpTail).symm

private theorem simpleOutside (L : ℕ)
    (tail : ∀ P Q : ℤ, Admissible P Q → ∀ n : ℕ, L ≤ n → NewPrime P Q n)
    {P Q : ℤ} (hp : Admissible P Q)
    (outside : 2 * radius L < P.natAbs ∨ radius L ^ 2 < Q.natAbs) :
    ∀ n : ℕ, 30 < n → NewPrime P Q n := by
  intro n hn
  by_contra hf
  have hi : n < L := lt_of_not_ge fun high => hf (tail P Q hp n high)
  have le : volume n ≤ radius L := Finset.le_sup (f := volume) (Finset.mem_Ico.mpr ⟨hn,hi⟩)
  obtain ⟨p,q⟩ := coefficients28 hp hn hf
  exact outside.elim (fun b => (not_lt_of_ge (p.trans (Nat.mul_le_mul_left 2 le))) b)
    (fun b => (not_lt_of_ge (q.trans (Nat.pow_le_pow_left le 2))) b)

theorem simple_all_indices {P Q : ℤ} (hp : Admissible P Q)
    (outside : 2 * radius integerLimit < P.natAbs ∨ radius integerLimit ^ 2 < Q.natAbs) :
    ∀ n : ℕ, 30 < n → NewPrime P Q n :=
  simpleOutside integerLimit Granville.sharpTail hp outside

#print axioms simple_correct
#print axioms simple_all_indices
end Granville.FiniteLucas
