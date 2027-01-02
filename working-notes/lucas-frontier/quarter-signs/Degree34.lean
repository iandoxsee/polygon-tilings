import Signs33

namespace Granville.Degree34
open Finset

/-- A pair of real signs can cancel only on opposite sides of a cut. -/
theorem mirror {j k m : ℕ} (ne : j ≠ m)
    (matchLen : (if j < k then k-1-j else j-k) =
                (if m < k then k-1-m else m-k)) :
    j+m+1 = 2*k ∧ ((j < k ∧ k ≤ m) ∨ (m < k ∧ k ≤ j)) := by
  split_ifs at matchLen <;> omega

/-- At most B sign vectors per event, even when each event permits
a different affine offset. -/
theorem avoid {α β : Type*} [Fintype α] [DecidableEq α]
    (events : Finset β) (bad : β → Finset α) (B : β → ℕ)
    (cap : ∀ i ∈ events, (bad i).card ≤ B i)
    (small : ∑ i ∈ events, B i < Fintype.card α) :
    ∃ b : α, ∀ i ∈ events, b ∉ bad i := by
  have h : (events.biUnion bad).card < (univ : Finset α).card :=
    by rw [card_univ]; exact lt_of_le_of_lt ((card_biUnion_le ..).trans
      (sum_le_sum cap)) small
  obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨b,fun i hi hbi => hb (mem_biUnion.mpr ⟨i,hi,hbi⟩)⟩

/-- The four terms at the conjugates where the trace does not vanish
cancel. z is the bounded twist and A the conjugate coefficient. -/
theorem place {F : Type*} [Field F] {A s t P Q x z : F}
    (ht : t*Q = P^2) (ha : A=P^2-s*Q) (hx : x^2 = z*A) (hp : P ≠ 0) :
    IsSquare (z*(t-s)*t) := by
  refine ⟨x*t/P, ?_⟩
  rw [← sq,div_pow,mul_pow,hx,ha]
  apply (eq_div_iff (pow_ne_zero 2 hp)).mpr
  rw [← ht]
  ring

#print axioms mirror
#print axioms avoid
#print axioms place
end Granville.Degree34
