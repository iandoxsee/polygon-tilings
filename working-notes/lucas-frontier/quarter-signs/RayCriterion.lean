import OddCore

namespace Granville.RayCriterion

/-- Reassemble the descended differences in a binary module, with
S the restriction image from the smaller field. -/
theorem reassemble {A I : Type*} [AddCommGroup A] [Fintype I]
    (S : AddSubgroup A) (x : A) (y : I → A)
    (binary : x + x = 0) (odd : Odd (Fintype.card I))
    (moving : ∑ i, y i = 0) (diff : ∀ i, x - y i ∈ S) :
    x ∈ S := by
  have m : (∑ i, (x - y i)) ∈ S := S.sum_mem (fun i _ => diff i)
  rw [Finset.sum_sub_distrib, moving, sub_zero, Finset.sum_const,
      Finset.card_univ] at m
  obtain ⟨k,h⟩ := odd
  rw [h, add_nsmul, mul_comm, mul_nsmul, two_nsmul, ← smul_add, binary,
      smul_zero, zero_add, one_nsmul] at m
  exact m

/-- Use the exact sequence after taking 2-primary components and
applying the odd projector. -/
theorem ray_exact {U R B C : Type*} [AddCommGroup U] [AddCommGroup R]
    [AddCommGroup B] [AddCommGroup C]
    (res : U →+ R) (j : R →+ B) (q : B →+ C)
    (atR : ∀ r, j r = 0 ↔ ∃ u, res u = r)
    (atB : ∀ b, q b = 0 ↔ ∃ r, j r = b)
    (onto : Function.Surjective q) :
    (∀ b, b = (0 : B)) ↔ (∀ c, c = (0 : C)) ∧ Function.Surjective res := by
  constructor
  · intro hz
    constructor
    · intro c
      obtain ⟨b,rfl⟩ := onto c
      rw [hz b, map_zero]
    · exact fun r => (atR r).mp (hz _)
  · rintro ⟨hc,hu⟩ b
    obtain ⟨r,rfl⟩ := (atB b).mp (hc _)
    exact (atR r).mpr (hu r)

/-- Two copies of a nonzero binary character component cannot be
covered by a map from a single copy. -/
theorem two_copies {A B : Type*} [Fintype A] [Fintype B]
    (same : Fintype.card A = Fintype.card B) (hn : 1 < Fintype.card B)
    (f : A → B × B) : ¬ Function.Surjective f := by
  intro onto
  have h := Fintype.card_le_of_surjective f onto
  rw [same,Fintype.card_prod] at h
  exact (not_lt_of_ge h) (by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hn (by omega : 0 < Fintype.card B))

#print axioms reassemble
#print axioms ray_exact
#print axioms two_copies
end Granville.RayCriterion
