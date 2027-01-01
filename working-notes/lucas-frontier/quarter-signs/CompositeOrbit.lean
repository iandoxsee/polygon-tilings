import OrbitDescent

namespace Granville.OrbitDescent

/-- The odd-prime valuation modules need only be fixed by the
subgroup. All other valuations are assumed already even. -/
theorem orbitValuation {A V : Type} [AddCommGroup A] [AddCommGroup V]
    {I : Type} [Fintype I] (odd : Odd (Fintype.card I))
    (act : I → A →+ A) (valuation : A →+ V)
    (binary : ∀ y : V, y+y=0) (x : A)
    (fixed : ∀ i, valuation (act i x) = valuation x)
    (zero : ∑ i, act i x = 0) : valuation x = 0 := by
  have v := congrArg valuation zero
  rw [map_sum, map_zero] at v
  simp only [fixed, Finset.sum_const, Finset.card_univ] at v
  obtain ⟨t, ht⟩ := odd
  rw [ht,add_smul,one_smul,mul_comm,mul_smul,two_smul,binary,smul_zero,zero_add] at v
  exact v

/-- Modulo a fixed prime above two, suppose the Fourier values on
generators factor through a common Bernoulli factor and a product of
Euler factors. A spanning witness with nonzero transform forces each
factor to be nonzero. The explicit transform identities are inputs. -/
theorem nonzeroFactors {B E I L : Type} [AddCommGroup B] [Field E]
    (transform : B →+ E) (digits : I → B) (scale : I → E)
    (bernoulli : E) (euler : L → E) (primes : Finset L)
    (formula : ∀ i, transform (digits i) =
      scale i * (bernoulli * ∏ l ∈ primes, euler l))
    (S : Finset I) (nz : transform (∑ i ∈ S, digits i) ≠ 0) :
    bernoulli ≠ 0 ∧ ∀ l ∈ primes, euler l ≠ 0 := by
  rw [map_sum] at nz
  have nonzero : bernoulli * ∏ l ∈ primes, euler l ≠ 0 := by
    intro h
    apply nz
    exact Finset.sum_eq_zero (fun i _ => by rw [formula, h, mul_zero])
  obtain ⟨b,p⟩ := mul_ne_zero_iff.mp nonzero
  exact ⟨b, Finset.prod_ne_zero_iff.mp p⟩

#print axioms orbitValuation
#print axioms nonzeroFactors
end Granville.OrbitDescent
