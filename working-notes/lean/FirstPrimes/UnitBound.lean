import FirstPrimes.NormBridge
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-! A ten-bit bound on the square classes of units, via Mathlib's Dirichlet theorem. -/
namespace FirstPrimes.UnitBound
open NumberField
open FirstPrimes.Index25 (O fZ)
noncomputable section

abbrev Codes (r : ℕ) := Fin 2 × (Fin r → Fin 2)

theorem representatives (K : Type) [Field K] [NumberField K] :
    ∃ rep : Codes (NumberField.Units.rank K) → (𝓞 K)ˣ,
      ∀ u : (𝓞 K)ˣ, ∃ i v, u = rep i * v^2 := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := NumberField.Units.torsion K)
  let a : (𝓞 K)ˣ := g
  let b := NumberField.Units.fundSystem K
  refine ⟨fun e => a ^ e.1.val * ∏ i, b i ^ (e.2 i).val, ?_⟩
  intro u
  obtain ⟨⟨z,f⟩, h, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg z)
  have hx : u = a^k * ∏ i, b i ^ f i := by
    subst z
    exact h
  let bit (n : ℤ) : Fin 2 := ⟨(n % 2).toNat, by omega⟩
  have split (x : (𝓞 K)ˣ) (n : ℤ) : x^n = x^(bit n).val * (x^(n/2))^2 := by
    have e : n = ((bit n).val:ℤ) + n/2 * 2 := by dsimp [bit]; omega
    calc
      x^n = x^(((bit n).val:ℤ) + n/2 * 2) := congrArg (x ^ ·) e
      _ = _ := by rw [zpow_add, zpow_natCast, zpow_mul, zpow_ofNat]
  refine ⟨(bit k, fun i => bit (f i)), a^(k/2) * ∏ i, b i ^ (f i/2), ?_⟩
  rw [hx, split a k, Finset.prod_congr rfl (fun i _ => split (b i) (f i)),
    Finset.prod_mul_distrib, Finset.prod_pow, mul_pow]
  dsimp only
  exact mul_mul_mul_comm _ _ _ _

local instance : CharZero O := by
  have deg : fZ.degree ≠ 0 := by
    have h : fZ.degree = 10 := by
      apply Polynomial.degree_eq_of_le_of_coeff_ne_zero
      · unfold fZ Index25.F
        compute_degree!
      · unfold fZ Index25.F
        refine ne_of_eq_of_ne ?_ (show (1:ℤ) ≠ 0 by decide)
        compute_degree!
    rw [h]
    decide
  exact charZero_of_injective_algebraMap (AdjoinRoot.of.injective_of_degree_ne_zero deg)

abbrev K25 := FractionRing O
variable [IsIntegrallyClosed O]

private theorem boundAux (L : Type) [Field L] [CharZero L] [Algebra O L] [IsFractionRing O L] : ∃ r : ℕ, r ≤ 9 ∧ ∃ rep : Codes r → Oˣ,
    ∀ u : Oˣ, ∃ i v, u = rep i * v^2 := by
  letI : IsScalarTower ℤ ℚ L := ⟨fun x y z => by simp [Algebra.smul_def, mul_assoc]⟩
  letI := IsIntegralClosure.of_isIntegrallyClosed O ℤ L
  letI := isAlgebraic_of_isFractionRing (R := ℤ) (S := O) ℚ L
  letI := IsIntegralClosure.isLocalization ℤ ℚ L O
  let b := (AdjoinRoot.powerBasis' Cyclic.monic).basis.localizationLocalization
    ℚ (nonZeroDivisors ℤ) L
  letI : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.of_basis b }
  have hdeg : Module.finrank ℚ L ≤ 10 := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin, AdjoinRoot.powerBasis'_dim]
    unfold fZ Index25.F
    compute_degree!
  have hr : NumberField.Units.rank L ≤ 9 := by
    rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank] at hdeg
    omega
  obtain ⟨rep,hrp⟩ := representatives L
  let e := Units.mapEquiv (RingOfIntegers.equiv (K := L) O).toMulEquiv
  refine ⟨_,hr,fun i => e (rep i), ?_⟩
  intro u
  obtain ⟨x,rfl⟩ := e.surjective u
  obtain ⟨i,v,hv⟩ := hrp x
  exact ⟨i, e v, by rw [hv, map_mul, map_pow]⟩

theorem bound : ∃ r : ℕ, r ≤ 9 ∧ ∃ rep : Codes r → Oˣ,
    ∀ u : Oˣ, ∃ i v, u = rep i * v^2 := boundAux K25

end
end FirstPrimes.UnitBound
