import Mathlib.NumberTheory.ArithmeticFunction

/-! The fixed-character argument for many commuting operators.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.CommonKernel

variable {G V : Type*} [AddCommGroup V] (D : G → V →+ V)

/-- If all the commuting operators cube to zero on a stable space, every
nonzero such space contains a simultaneous nonzero kernel vector. -/
theorem common (comm : ∀ a b x, D a (D b x) = D b (D a x))
    (C : V → Prop) (stable : ∀ a x, C x → C (D a x))
    (kill : ∀ a x, C x → D a (D a (D a x)) = 0)
    (exists_ne : ∃ x, C x ∧ x ≠ 0) (s : Finset G) :
    ∃ x, C x ∧ x ≠ 0 ∧ ∀ a ∈ s, D a x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x,h,k⟩ := exists_ne
    exact ⟨x,h,k,by simp⟩
  | @insert a s _ ih =>
    obtain ⟨x,h,k,w⟩ := ih
    have lift : ∀ y, (∀ b ∈ s, D b y = 0) → ∀ b ∈ s, D b (D a y) = 0 := by
      intro y hy b hb
      rw [comm, hy b hb, map_zero]
    have extend : ∀ y, D a y = 0 → (∀ b ∈ s, D b y = 0) →
        ∀ b ∈ insert a s, D b y = 0 := by
      intro y u v b hb
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact u
      · exact v b hbs
    by_cases z : D a x = 0
    · exact ⟨x,h,k,extend _ z w⟩
    have h' := stable a x h
    by_cases zz : D a (D a x) = 0
    · exact ⟨D a x,h',z,extend _ zz (lift _ w)⟩
    exact ⟨_,stable a _ h',zz,extend _ (kill a x h) (lift _ (lift _ w))⟩

#print axioms common
end FirstPrimes.CommonKernel
