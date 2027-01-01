import GranvilleProof

open LayerPrimitive
namespace Granville

/-- A finite set of pairs outside of which *every* index above 30 works. -/
theorem finite_bad_pairs :
    {z : ℤ × ℤ | Admissible z.1 z.2 ∧ ∃ n, 30 < n ∧ ¬ NewPrime z.1 z.2 n}.Finite := by
  apply (finite_exceptions.image (fun z => (z.1,z.2.1))).subset
  rintro ⟨P,Q⟩ ⟨h,n,hn,bad⟩
  exact ⟨(P,Q,n),⟨h,hn,bad⟩,rfl⟩

lemma boundary_admissible : Admissible 1 2 := by
  refine ⟨by decide, by decide, by simp, by decide, ?_⟩
  have odd (i : ℕ) : ∃ t : ℤ, U 1 2 (i+1) = 2*t+1 := by
    induction i with
    | zero => exact ⟨0, by decide⟩
    | succ i ih =>
      obtain ⟨t,ht⟩ := ih
      exact ⟨t-U 1 2 i, by rw [recU i,ht]; ring⟩
  rintro (_|i) hi zero
  · omega
  obtain ⟨t,ht⟩ := odd i
  omega

def OddCutoff (N : ℕ) : Prop :=
  ∀ P Q, Admissible P Q → ∀ n, N ≤ n → HasWitness P Q n

/-- There is a least universal starting index. The open question is whether it is 31. -/
theorem least_cutoff :
    ∃ N : ℕ, 31 ≤ N ∧ OddCutoff N ∧ ∀ M, OddCutoff M → N ≤ M := by
  classical
  have ex : ∃ N, OddCutoff N := eventual_odd
  have ok : OddCutoff (Nat.find ex) := Nat.find_spec ex
  refine ⟨Nat.find ex, ?_, ok, fun _ h => Nat.find_min' ex h⟩
  by_contra! lo
  exact boundary30 (ok 1 2 boundary_admissible 30 (by omega))

#print axioms finite_bad_pairs
#print axioms least_cutoff
end Granville
