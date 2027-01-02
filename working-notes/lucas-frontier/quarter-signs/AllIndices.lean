import FiniteLucas

namespace Granville.FiniteLucas
open LayerPrimitive ExceptionAudit RationalTriple

/-- All exceptional triples up to an exclusive cutoff, by integer arithmetic. -/
def failures (L : ℕ) : Finset (ℕ × ℤ × ℤ) :=
  (Finset.Ico 31 L).biUnion fun n =>
    ({n} : Finset ℕ) ×ˢ
      ((interval (2 * volume n) ×ˢ interval (volume n ^ 2)).filter fun z =>
        Admissible z.1 z.2 ∧ ¬nonsquare (Audit27.clean n (last z.1 z.2 n)))

theorem mem_failures {n L : ℕ} {P Q : ℤ} :
    (n,P,Q) ∈ failures L ↔
      30 < n ∧ n < L ∧ Admissible P Q ∧ ¬HasWitness P Q n := by
  simp only [failures, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_product,
    Finset.mem_singleton, Finset.mem_filter]
  constructor
  · rintro ⟨m,⟨h,l⟩,rfl,_,hp,hf⟩
    exact ⟨h,l,hp,fun w => hf ((test hp h).mp w)⟩
  · rintro ⟨h,l,hp,hf⟩
    obtain ⟨p,q⟩ := coefficients hp h hf
    refine ⟨n,⟨h,l⟩,rfl,⟨?_,?_⟩,hp,fun e => hf ((test hp h).mpr e)⟩
    · rw [interval,Finset.mem_Icc]
      omega
    · rw [interval,Finset.mem_Icc]
      omega

theorem complete {n : ℕ} {P Q : ℤ} :
    (n,P,Q) ∈ failures integerLimit ↔
      30 < n ∧ Admissible P Q ∧ ¬HasWitness P Q n := by
  rw [mem_failures]
  exact ⟨fun ⟨h,_,hp,hf⟩ => ⟨h,hp,hf⟩,
    fun ⟨h,hp,hf⟩ => ⟨h,lt_of_not_ge (fun hi => hf (Granville.oddTail P Q hp n hi)),hp,hf⟩⟩

def exceptions (L : ℕ) : Finset (ℤ × ℤ) := (failures L).image Prod.snd

private theorem project (L : ℕ) {P Q : ℤ} :
    (P,Q) ∈ exceptions L ↔ ∃ n, (n,P,Q) ∈ failures L := by
  rw [exceptions,Finset.mem_image]
  constructor
  · rintro ⟨⟨n,p,q⟩,h,e⟩
    change (p,q) = (P,Q) at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨n,h⟩
  · rintro ⟨n,h⟩
    exact ⟨(n,P,Q),h,rfl⟩

theorem exceptional_iff {P Q : ℤ} : (P,Q) ∈ exceptions integerLimit ↔
    Admissible P Q ∧ ∃ n : ℕ, 30 < n ∧ ¬HasWitness P Q n := by
  rw [project]
  simp only [complete]
  exact ⟨fun ⟨n,h,hp,hf⟩ => ⟨hp,n,h,hf⟩, fun ⟨hp,n,h,hf⟩ => ⟨n,h,hp,hf⟩⟩

/-- This cap is independent of the pair and of the index being tested. -/
def radius (L : ℕ) : ℕ := (Finset.Ico 31 L).sup volume

private theorem uniform (L : ℕ)
    (tail : ∀ P Q : ℤ, Admissible P Q → ∀ n : ℕ, L ≤ n → HasWitness P Q n)
    {P Q : ℤ} (hp : Admissible P Q)
    (outside : 2 * radius L < P.natAbs ∨ radius L ^ 2 < Q.natAbs) :
    ∀ n : ℕ, 30 < n → HasWitness P Q n := by
  intro n hn
  by_contra hf
  have hi : n < L := lt_of_not_ge fun high => hf (tail P Q hp n high)
  have le : volume n ≤ radius L := Finset.le_sup (f := volume) (Finset.mem_Ico.mpr ⟨hn,hi⟩)
  obtain ⟨p,q⟩ := coefficients hp hn hf
  exact outside.elim (fun b => (not_lt_of_ge (p.trans (Nat.mul_le_mul_left 2 le))) b)
    (fun b => (not_lt_of_ge (q.trans (Nat.pow_le_pow_left le 2))) b)

theorem all_indices {P Q : ℤ} (hp : Admissible P Q)
    (outside : 2 * radius integerLimit < P.natAbs ∨ radius integerLimit ^ 2 < Q.natAbs) :
    ∀ n : ℕ, 30 < n → HasWitness P Q n :=
  uniform integerLimit Granville.oddTail hp outside

#print axioms complete
#print axioms exceptional_iff
#print axioms all_indices
end Granville.FiniteLucas
