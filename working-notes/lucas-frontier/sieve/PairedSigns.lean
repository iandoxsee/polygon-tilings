import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Rank bounds for two readings of a circular unit.
The number-field and component identifications are hypotheses.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.PairedSigns
open Module LinearMap

variable {K V U W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup W] [Module K W]

/-- f maps circular units to units modulo squares. The combined reading
consists of signs and the unramified dyadic digit. v is the valuation
of the index, also the valuation of the faithful class contribution. -/
theorem paired (f : V →ₗ[K] U) (readout : U →ₗ[K] W) (v : ℕ)
    (index : finrank K (ker f) ≤ v)
    (odd : finrank K (ker f) = 0 → v = 0)
    (unramified : finrank K (ker readout) ≤ v) :
    finrank K (ker (readout.comp f)) ≤ 2*v ∧
    (finrank K (ker (readout.comp f)) = 0 ↔ v = 0) := by
  let S := ker (readout.comp f)
  have low : finrank K (ker f) ≤ finrank K S :=
    Submodule.finrank_mono (ker_le_ker_comp f readout)
  have hi : finrank K (ker (f.domRestrict S)) ≤ finrank K (ker f) := by
    rw [← Submodule.finrank_map_subtype_eq S]
    apply Submodule.finrank_mono
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have bound : finrank K (range (f.domRestrict S)) ≤ v := by
    apply le_trans _ unramified
    apply Submodule.finrank_mono
    rintro _ ⟨x, rfl⟩
    exact x.property
  have add := (f.domRestrict S).finrank_range_add_finrank_ker
  change finrank K S ≤ 2*v ∧ (finrank K S = 0 ↔ v = 0)
  omega

#print axioms paired
end FirstPrimes.PairedSigns
