import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
Saturation in the residue-disc argument. The field of the scalar coefficients
can have smaller residue degree than the module of logarithms. No bound on the
number of basis vectors or the extension degree is imposed.
-/
namespace FirstPrimes.LogSaturation
open Submodule
variable {R k M N ι : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field k] [AddCommGroup M] [Module R M] [NoZeroSMulDivisors R M]
  [AddCommGroup N] [Module k N] [Fintype ι]

/-- The coefficients and vectors reduce compatibly. -/
structure Reduction (ρ : R →+* k) (red : M →+ N) (p : R) : Prop where
  irr : Irreducible p
  ker : ∀ r, ρ r = 0 ↔ p ∣ r
  compat : ∀ r x, red (r • x) = ρ r • red x

variable {ρ : R →+* k} {red : M →+ N} {p : R} {v : ι → M} {x : M}
  (H : Reduction ρ red p)
include H

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem cancel_uniformizer (hi : LinearIndependent k (red ∘ v))
    (hx : p • x ∈ span R (Set.range v)) : x ∈ span R (Set.range v) := by
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun R).mp hx
  have hzero : ρ p = 0 := (H.ker p).mpr (dvd_refl p)
  have h := congrArg red hc
  simp only [map_sum, H.compat, hzero, zero_smul] at h
  have div : ∀ i, p ∣ c i := fun i =>
    (H.ker _).mp ((Fintype.linearIndependent_iff.mp hi) (ρ ∘ c) h i)
  choose d hd using div
  apply (mem_span_range_iff_exists_fun R).mpr
  refine ⟨d, smul_right_injective M H.irr.ne_zero ?_⟩
  change p • (∑ i, d i • v i) = p • x
  rw [Finset.smul_sum, ← hc]
  simp only [hd, smul_smul]

theorem saturate (hi : LinearIndependent k (red ∘ v))
    {r : R} (hr : r ≠ 0) (hx : r • x ∈ span R (Set.range v)) :
    x ∈ span R (Set.range v) := by
  obtain ⟨n,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr H.irr
  have h := (span R (Set.range v)).smul_mem (↑u⁻¹ : R) hx
  rw [smul_smul, ← mul_assoc, Units.inv_mul, one_mul] at h
  clear hr hx
  induction n with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ', mul_smul] at h
    exact ih (cancel_uniformizer H hi h)

variable {F W : Type*} [Field F] [Algebra R F] [IsFractionRing R F]
  [AddCommGroup W] [Module R W] [Module F W] [IsScalarTower R F W]
  (j : M →ₗ[R] W) (hj : Function.Injective j)
include hj

/-- Any integral vector in the fraction-field span reduces into the span
of the reduced independent vectors. The proof clears common denominators. -/
theorem reduce_fraction_span (hi : LinearIndependent k (red ∘ v))
    (hx : j x ∈ span F (Set.range (j ∘ v))) :
    red x ∈ span k (Set.range (red ∘ v)) := by
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun F).mp hx
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors R) Finset.univ c
  have hd : ∀ i, ∃ d : R, algebraMap R F d = (b : R) • c i :=
    fun i => hb i (Finset.mem_univ i)
  choose d he using hd
  have h : x ∈ span R (Set.range v) := by
    apply saturate H hi (nonZeroDivisors.ne_zero b.property)
    apply (mem_span_range_iff_exists_fun R).mpr
    refine ⟨d, hj ?_⟩
    rw [map_sum, map_smul, ← hc, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, ← IsScalarTower.algebraMap_smul F, he, smul_assoc]
    rfl
  obtain ⟨a,ha⟩ := (mem_span_range_iff_exists_fun R).mp h
  apply (mem_span_range_iff_exists_fun k).mpr
  refine ⟨ρ ∘ a, ?_⟩
  simpa only [map_sum, H.compat, Function.comp_apply] using congrArg red ha

/-- Independence lifts to the fraction field. Delete one column and
apply saturation to the remaining independent columns. -/
theorem lift_independent (hi : LinearIndependent k (red ∘ v)) :
    LinearIndependent F (j ∘ v) := by
  classical
  rw [linearIndependent_iff_notMem_span]
  intro i h
  apply (linearIndependent_iff_notMem_span.mp hi) i
  rw [Set.image_eq_range] at h ⊢
  let s := (Set.univ \ {i} : Set ι)
  exact reduce_fraction_span H j hj (v := v ∘ (Subtype.val : s → ι))
    (hi.comp Subtype.val Subtype.val_injective) h

variable {G : Submodule F W} [FiniteDimensional F G]
  (hmem : ∀ i, j (v i) ∈ G) (hrank : Module.finrank F G ≤ Fintype.card ι)
include hmem hrank

/-- The upper rank bound need only hold on the global logarithms. -/
theorem global_span (hi : LinearIndependent k (red ∘ v)) :
    span F (Set.range (j ∘ v)) = G := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hmem i
  · rw [finrank_span_eq_card (lift_independent (F := F) H j hj hi)]
    exact hrank

def extend (v : ι → N) (x : N) (i : Option ι) := i.casesOn' x v

/-- Known global center. The reduced secant cannot be the new tangent. -/
theorem exclude_secant {D : N}
    (hi : LinearIndependent k (extend (red ∘ v) D))
    (hx : j x ∈ G) (hD : red x = D) : False := by
  obtain ⟨hi',hn⟩ := linearIndependent_option'.mp hi
  rw [← global_span H j hj hmem hrank hi'] at hx
  exact hn (hD ▸ reduce_fraction_span H j hj hi' hx)

/-- Unconfirmed center. No residue-field multiple of the tangent moves
the reduced center logarithm into the global span. -/
theorem exclude_affine {D L : N} {a : k}
    (hi : LinearIndependent k (extend (extend (red ∘ v) D) L))
    (hx : j x ∈ G) (hL : red x = L + a • D) : False := by
  obtain ⟨hi',hn⟩ := linearIndependent_option'.mp hi
  have hi₀ := (linearIndependent_option'.mp hi').1
  rw [← global_span H j hj hmem hrank hi₀] at hx
  have h := reduce_fraction_span H j hj hi₀ hx
  let S := span k (Set.range (extend (red ∘ v) D))
  have hs : red x ∈ S := by
    apply span_mono _ h
    rintro _ ⟨i,rfl⟩
    exact ⟨some i,rfl⟩
  have hd : D ∈ S := subset_span ⟨none,rfl⟩
  rw [hL] at hs
  exact hn (by simpa using S.sub_mem hs (S.smul_mem a hd))

end FirstPrimes.LogSaturation
