import LucasEndpoint

open LayerPrimitive OAI.NumberTheory.Vojta.Unbounded
namespace Granville

/-- Periodicity of the actual sequence, starting at index zero. -/
def Nonperiodic (P Q : ℤ) : Prop :=
  ¬ ∃ t : ℕ, 0 < t ∧ ∀ i, U P Q (t+i) = U P Q i

variable {P Q : ℤ}

lemma adjacent_coprime (h : IsCoprime P Q) (j : ℕ) :
    IsCoprime (U P Q j) (U P Q (j+1)) ∧ IsCoprime (U P Q (j+1)) Q := by
  induction j with
  | zero => exact ⟨⟨0,1,by simp [U]⟩,⟨1,0,by simp [U]⟩⟩
  | succ j ih =>
    rw [recU j, IsCoprime.mul_sub_right_right_iff, IsCoprime.sub_mul_left_left_iff]
    exact ⟨ih.2.mul_right ih.1.symm, h.mul_left ih.2⟩

lemma no_zero (cop : IsCoprime P Q) (np : Nonperiodic P Q) (j : ℕ) (hj : 0 < j) :
    U P Q j ≠ 0 := by
  intro zero
  have c := (adjacent_coprime cop j).1
  rw [zero, isCoprime_zero_left, Int.isUnit_iff] at c
  have shift (i : ℕ) : U P Q (j+i) = U P Q (j+1)*U P Q i := by
    cases i with
    | zero => simp [U,zero]
    | succ i =>
      rw [← Nat.add_assoc, LayerPrimitive.addition j i, zero]
      ring
  apply np
  refine ⟨j+j, by omega, fun i => ?_⟩
  rw [Nat.add_assoc, shift, shift i]
  rcases c with c|c <;> rw [c] <;> ring

lemma repeated_pair (cop : IsCoprime P Q) :
    P^2-4*Q = 0 ↔ Q = 1 ∧ (P = 2 ∨ P = -2) := by
  constructor
  · intro z
    have d : Q ∣ P*P := ⟨4, by linarith⟩
    rcases Int.isUnit_iff.mp ((cop.mul_left cop).symm.isUnit_of_dvd d) with h|h
    · refine ⟨h, ?_⟩
      have f : (P-2)*(P+2) = 0 := by linarith
      rcases mul_eq_zero.mp f with e|e <;> omega
    · nlinarith [sq_nonneg P]
  · rintro ⟨rfl,rfl|rfl⟩ <;> norm_num

lemma repeated_values (j : ℕ) : U 2 1 j = j := by
  match j with
  | 0 => simp [U]
  | 1 => simp [U]
  | i+2 =>
    rw [recU, repeated_values (i+1), repeated_values i]
    push_cast
    ring

/-- A literal nonperiodicity hypothesis alone admits a counterexample. -/
theorem literal_counterexample :
    (2:ℤ) ≠ 0 ∧ (1:ℤ) ≠ 0 ∧ IsCoprime (2:ℤ) 1 ∧ Nonperiodic 2 1 ∧
    ∀ n, ¬ HasWitness 2 1 n := by
  refine ⟨by decide, by decide, by simp, ?_, ?_⟩
  · rintro ⟨t,ht,h⟩
    have e := h 0
    rw [repeated_values, repeated_values] at e
    omega
  · rintro n ⟨p,r,_,hd,_⟩
    apply hd
    norm_num

/-- The exact distinction for coprime, nonzero, nonperiodic sequences. -/
def SectionSeven : Prop :=
  ∃ N : ℕ, ∀ P Q : ℤ, P ≠ 0 → Q ≠ 0 → IsCoprime P Q → Nonperiodic P Q →
    ∀ n : ℕ, N ≤ n →
      (NewPrime P Q n ↔ P^2-4*Q ≠ 0) ∧ (HasWitness P Q n ↔ P^2-4*Q ≠ 0)

theorem seven_of_sharp (abc : SharpHigherAbc) : SectionSeven := by
  obtain ⟨N,H⟩ := new_of_sharp abc
  obtain ⟨M,G⟩ := odd_of_sharp abc
  refine ⟨max N M, fun P Q p q cop np n hn => ?_⟩
  have adm (d : P^2-4*Q ≠ 0) : Admissible P Q := ⟨p,q,cop,d,no_zero cop np⟩
  refine ⟨⟨?_,fun d => H P Q (adm d) n (by omega)⟩,
    ⟨?_,fun d => G P Q (adm d) n (by omega)⟩⟩
  · rintro ⟨r,_,_,_,hd,_⟩ z
    exact hd (z.symm ▸ dvd_zero _)
  · rintro ⟨r,_,_,hd,_⟩ z
    exact hd (z.symm ▸ dvd_zero _)

#print axioms literal_counterexample
#print axioms repeated_pair
#print axioms seven_of_sharp
end Granville
