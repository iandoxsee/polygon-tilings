/- Run directly with Lean 4.34.1. This file checks only the abstract mask
   implication in uniform-projection.md, not the arithmetic hypotheses. -/
namespace Granville.UniformProjection

variable {A W P : Type}

/-- For a branch tuple, its difference with any translate, corrected by
    the global half, has zero parity. If the only everywhere-even tuple
    in the kernel is zero, the tuple is affine. -/
theorem affine
    (shift : A → A → A) (o : A) (atOrigin : ∀ s, shift s o = s)
    (flip : Bool → W → W) (parity : W → P)
    (toggle : Bool → P → P)
    (comm : ∀ b w, parity (flip b w) = toggle b (parity w))
    (ker : (A → W) → Prop)
    (stable : ∀ a, ker a → ∀ s, ker (fun g => a (shift s g)))
    (global : ∀ a, ker a → ∀ b, ker (fun g => flip b (a g)))
    (injective : ∀ a b, ker a → ker b → (∀ g, parity (a g) = parity (b g)) → a = b)
    (a : A → W) (ha : ker a) (chi : A → Bool)
    (branch : ∀ s g, parity (a (shift s g)) = toggle (chi s) (parity (a g))) :
    ∀ s, a s = flip (chi s) (a o) := by
  intro s
  have h := injective _ _ (stable a ha s) (global a ha (chi s))
    (fun g => (branch s g).trans (comm _ _).symm)
  have e := congrFun h o
  change a (shift s o) = flip (chi s) (a o) at e
  rwa [atOrigin] at e

/-- For a finite list of commuting involutions, any stable binary
    subspace with a nonzero element contains a common nonzero fixed
    vector. Membership below includes the requirement of being nonzero. -/
theorem fixed (act : A → W → W) (diff : W → W → W)
    (comm : ∀ s t w, act s (act t w) = act t (act s w))
    (inv : ∀ s w, act s (act s w) = w)
    (linear : ∀ s a b, act s (diff a b) = diff (act s a) (act s b))
    (sym : ∀ a b, diff a b = diff b a)
    (nz : W → Prop)
    (closed : ∀ s a, nz a → act s a ≠ a → nz (diff (act s a) a))
    (exists_nz : ∃ a, nz a)
    (generators : List A) :
    ∃ w, nz w ∧ ∀ s ∈ generators, act s w = w := by
  induction generators with
  | nil =>
    obtain ⟨w,hw⟩ := exists_nz
    exact ⟨w,hw,by simp⟩
  | cons s tail ih =>
    obtain ⟨w,hw,all⟩ := ih
    by_cases h : act s w = w
    · exact ⟨w,hw,by simpa using And.intro h all⟩
    · refine ⟨diff (act s w) w,closed s w hw h,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · rw [linear,inv,sym]
      · rw [linear,comm t s,all t ht]

#print axioms affine
#print axioms fixed
end Granville.UniformProjection
