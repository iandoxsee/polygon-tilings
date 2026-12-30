import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Tactic.Ring

/-! Quadratic descent with a prescribed square root of the norm.

If D has norm y², recovering y itself matters for residue tests. The
choice of sign is retained in y = X N(z), including when D = -y.
The first argument works with a nontrivial field involution. Then we
descend to the actual base field of a separable quadratic extension.

Ian Doxsee used Astra 6.3 extensively. -/

namespace FirstPrimes.QuadraticLift

variable {K : Type*} [Field K]

/-- Explicit quadratic Hilbert 90, without dividing by D+y. -/
theorem hilbert90 (σ : K ≃+* K) (inv : Function.Involutive σ)
    (moves : ∃ t, σ t ≠ t) {D y : K}
    (fix : σ y = y) (hn : D * σ D = y ^ 2) :
    ∃ z : K, z ≠ 0 ∧ D * σ z = y * z := by
  by_cases h : D + y = 0
  · obtain ⟨t,ht⟩ := moves
    refine ⟨σ t - t, sub_ne_zero.mpr ht, ?_⟩
    rw [map_sub, inv t, eq_neg_of_add_eq_zero_left h]
    ring
  · refine ⟨D + y, h, ?_⟩
    rw [map_add, fix, mul_add, hn]
    ring

/-- X is fixed and z is nonzero. There is no sign ambiguity in y. -/
theorem descent (σ : K ≃+* K) (inv : Function.Involutive σ)
    (moves : ∃ t, σ t ≠ t) {D y : K} (hy : y ≠ 0)
    (fix : σ y = y) (hn : D * σ D = y ^ 2) :
    ∃ X z : K, σ X = X ∧ X ≠ 0 ∧ z ≠ 0 ∧ D = X * z ^ 2 ∧ y = X * (z * σ z) := by
  obtain ⟨z,hz,hd⟩ := hilbert90 σ inv moves fix hn
  have hs : σ z ≠ 0 := (map_ne_zero σ).mpr hz
  have hu : z * σ z ≠ 0 := mul_ne_zero hz hs
  let X := y / (z * σ z)
  have hX : X * (z * σ z) = y := div_mul_cancel₀ y hu
  refine ⟨X,z,?_,div_ne_zero hy hu,hz,?_,hX.symm⟩
  · dsimp [X]
    rw [map_div₀, map_mul, inv z, fix, mul_comm (σ z)]
  · apply mul_right_cancel₀ hs
    rw [hd, ← hX]
    ring

/-- Conjugation can pair the factors in any order. -/
theorem pairing {ι : Type*} (s : Finset ι) (σ : K ≃+* K)
    (A B : ι → K) (h : σ (∏ i ∈ s, A i) = ∏ i ∈ s, B i) :
    (∏ i ∈ s, A i) * σ (∏ i ∈ s, A i) = ∏ i ∈ s, A i * B i := by
  rw [h, Finset.prod_mul_distrib]

/-- A square is required only for the entire paired product. -/
theorem paired_descent {ι : Type*} (s : Finset ι) (σ : K ≃+* K)
    (inv : Function.Involutive σ) (moves : ∃ t, σ t ≠ t)
    (A : ι → K) {y : K} (hy : y ≠ 0) (fix : σ y = y)
    (hn : (∏ i ∈ s, A i * σ (A i)) = y ^ 2) :
    ∃ X z : K, σ X = X ∧ X ≠ 0 ∧ z ≠ 0 ∧
      (∏ i ∈ s, A i) = X * z ^ 2 ∧ y = X * (z * σ z) :=
  descent σ inv moves hy fix ((pairing s σ A (fun i => σ (A i)) (map_prod σ A s)).trans hn)

section Quadratic

variable {F : Type*} [Field F] [Algebra F K]
    [Algebra.IsQuadraticExtension F K] [Algebra.IsSeparable F K]

private theorem card_aut : Nat.card (K ≃ₐ[F] K) = 2 :=
  (IsGalois.card_aut_eq_finrank F K).trans (Algebra.IsQuadraticExtension.finrank_eq_two F K)

/-- In degree two the field norm is the product of the two conjugates. -/
theorem norm_pair (σ : K ≃ₐ[F] K) (hs : σ ≠ 1) (x : K) :
    algebraMap F K (Algebra.norm F x) = x * σ x := by
  classical
  have h : ({1,σ} : Finset (K ≃ₐ[F] K)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_pair hs.symm, Finset.card_univ, ← Nat.card_eq_fintype_card, card_aut]
  rw [Algebra.norm_eq_prod_automorphisms, ← h]
  simp [hs.symm]

/-- The coefficient X really belongs to the base field F. -/
theorem norm_descent {D : K} {y : F} (hy : y ≠ 0) (hn : Algebra.norm F D = y ^ 2) :
    ∃ X : F, ∃ z : K, X ≠ 0 ∧ z ≠ 0 ∧
      D = algebraMap F K X * z ^ 2 ∧ y = X * Algebra.norm F z := by
  have hc : Nat.card (K ≃ₐ[F] K) = 2 := card_aut
  haveI : Nontrivial (K ≃ₐ[F] K) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card, hc]; decide)
  obtain ⟨σ,hs⟩ := exists_ne (1 : K ≃ₐ[F] K)
  have inv : Function.Involutive σ.toRingEquiv := by
    have hσ : σ * σ = 1 := by rw [← sq, ← hc]; exact pow_card_eq_one'
    intro x
    change σ (σ x) = x
    rw [← AlgEquiv.mul_apply, hσ, AlgEquiv.one_apply]
  have moves : ∃ t, σ.toRingEquiv t ≠ t := by
    by_contra! e
    exact hs (AlgEquiv.ext fun x => e x)
  have hp : D * σ D = algebraMap F K y ^ 2 := by
    rw [← norm_pair σ hs, hn, map_pow]
  obtain ⟨X,z,_,_,hz,hd,hY⟩ :=
    descent σ.toRingEquiv inv moves ((map_ne_zero (algebraMap F K)).mpr hy) (σ.commutes y) hp
  have hu : algebraMap F K (Algebra.norm F z) ≠ 0 := by
    rw [norm_pair σ hs]
    exact mul_ne_zero hz ((map_ne_zero σ).mpr hz)
  have eq : algebraMap F K (y / Algebra.norm F z) = X := by
    rw [map_div₀, div_eq_iff hu, norm_pair σ hs]
    exact hY
  refine ⟨y / Algebra.norm F z,z,?_,hz,?_,?_⟩
  · exact div_ne_zero hy ((map_ne_zero (algebraMap F K)).mp hu)
  · rw [eq]; exact hd
  · exact (div_mul_cancel₀ y ((map_ne_zero (algebraMap F K)).mp hu)).symm

/-- Finite products descend with one common base-field coefficient. -/
theorem norm_product_descent {ι : Type*} (s : Finset ι) (A : ι → K)
    {y : F} (hy : y ≠ 0) (hn : (∏ i ∈ s, Algebra.norm F (A i)) = y ^ 2) :
    ∃ X : F, ∃ z : K, X ≠ 0 ∧ z ≠ 0 ∧
      (∏ i ∈ s, A i) = algebraMap F K X * z ^ 2 ∧ y = X * Algebra.norm F z :=
  norm_descent hy ((map_prod (Algebra.norm F) A s).trans hn)

/-- Individual factors may live only in a splitting field L above K.
If the two products represent D and its conjugate, the paired square
identity in L suffices for descent all the way to F. -/
theorem splitting_field_descent {L : Type*} [Field L] [Algebra K L]
    (σ : K ≃ₐ[F] K) (hs : σ ≠ 1)
    {ι : Type*} (s : Finset ι) (A B : ι → L) {D : K} {y : F} (hy : y ≠ 0)
    (ha : algebraMap K L D = ∏ i ∈ s, A i)
    (hb : algebraMap K L (σ D) = ∏ i ∈ s, B i)
    (hn : (∏ i ∈ s, A i * B i) = algebraMap K L (algebraMap F K y) ^ 2) :
    ∃ X : F, ∃ z : K, X ≠ 0 ∧ z ≠ 0 ∧
      D = algebraMap F K X * z ^ 2 ∧ y = X * Algebra.norm F z := by
  apply norm_descent hy
  apply (algebraMap F K).injective
  rw [norm_pair σ hs, map_pow]
  apply (algebraMap K L).injective
  rw [map_mul, ha, hb, ← Finset.prod_mul_distrib, map_pow]
  exact hn

end Quadratic

#print axioms hilbert90
#print axioms descent
#print axioms pairing
#print axioms paired_descent
#print axioms norm_pair
#print axioms norm_descent
#print axioms norm_product_descent
#print axioms splitting_field_descent

end FirstPrimes.QuadraticLift
