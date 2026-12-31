import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Dimension argument for the half-signature bound. Each step loses
at most the number of cycles of the corresponding translation.
Ian Doxsee used Astra 6.3 extensively in the underlying research. -/
namespace FirstPrimes.HalfSignature
open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

def image (A : Subspace K V) : List (V →ₗ[K] V) → Subspace K V
  | [] => A
  | f :: fs => image (A.map f) fs

noncomputable def loss (fs : List (V →ₗ[K] V)) : ℕ :=
  (fs.map fun f => finrank K (ker f)).sum

theorem oneStep (A : Subspace K V) (f : V →ₗ[K] V) :
    finrank K A ≤ finrank K (A.map f) + finrank K (ker f) := by
  let j : ker (f.domRestrict A) →ₗ[K] ker f :=
    (A.subtype.comp (ker (f.domRestrict A)).subtype).codRestrict (ker f)
      (fun x => x.property)
  have hj : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : ker f => z.val) h
  have b := finrank_le_finrank_of_injective hj
  have e := finrank_range_add_finrank_ker (f.domRestrict A)
  rw [range_domRestrict] at e
  exact e.symm.trans_le (Nat.add_le_add_left b _)

theorem steps (A : Subspace K V) (fs : List (V →ₗ[K] V)) :
    finrank K A ≤ finrank K (image A fs) + loss fs := by
  induction fs generalizing A with
  | nil => simp [image,loss]
  | cons f fs ih =>
    have h := (oneStep A f).trans (Nat.add_le_add_right (ih (A.map f)) _)
    simp only [image,loss,List.map_cons,List.sum_cons] at *
    omega

theorem halfBound (B A : Subspace K V) (fs : List (V →ₗ[K] V))
    (pair : V ≃ₗ[K] Dual K V) (extra : ℕ)
    (lift : finrank K B ≤ finrank K A + extra)
    (miss : ∀ x ∈ image A fs, ∀ y ∈ B, pair x y = 0) :
    2 * finrank K B ≤ finrank K V + loss fs + extra := by
  have sub : (image A fs).map pair.toLinearMap ≤ B.dualAnnihilator := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
    exact (Submodule.mem_dualAnnihilator _).mpr (miss x hx)
  have h := Submodule.finrank_mono sub
  rw [pair.finrank_map_eq] at h
  have b := Subspace.finrank_add_finrank_dualAnnihilator_eq B
  have e := steps A fs
  omega

#print axioms halfBound
end FirstPrimes.HalfSignature

namespace FirstPrimes.HalfSignature
open Module LinearMap
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Apply the whole product as one map to keep its exact kernel. -/
theorem exactBound (B : Subspace K V) (D : V →ₗ[K] V)
    (pair : V ≃ₗ[K] Dual K V)
    (miss : ∀ x ∈ B, ∀ y ∈ B, pair (D x) y = 0) :
    2 * finrank K B ≤ finrank K V + finrank K (ker D) := by
  have h := halfBound B B [D] pair 0 (by omega) (by
    intro z hz
    change z ∈ B.map D at hz
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
    exact miss x hx)
  simpa [loss] using h

#print axioms exactBound
end FirstPrimes.HalfSignature
