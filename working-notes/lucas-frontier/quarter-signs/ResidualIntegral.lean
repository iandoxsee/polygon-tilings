import TargetFactors

noncomputable section
namespace Granville
open NumberField OAI.NumberTheory.ABC.Rational

variable {K : Type} [Field K]

private def clears (I : Ideal (𝓞 K)) (u : K) : Prop :=
  ∀ x : 𝓞 K, x ∈ I → IsIntegral ℤ ((x:K) * u)

private theorem clears_one : clears (1 : Ideal (𝓞 K)) (1:K) := by
  intro x _
  rw [mul_one]
  exact x.isIntegral_coe

private theorem clears_mul {I J : Ideal (𝓞 K)} {u v : K}
    (hI : clears I u) (hJ : clears J v) : clears (I * J) (u * v) := by
  intro x hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    change IsIntegral ℤ (((a:K) * b) * (u * v))
    rw [mul_mul_mul_comm]
    exact (hI a ha).mul (hJ b hb)
  · intro a b ha hb
    change IsIntegral ℤ (((a:K) + b) * (u * v))
    rw [add_mul]
    exact ha.add hb

private theorem clears_pow {I : Ideal (𝓞 K)} {u : K}
    (hI : clears I u) (n : ℕ) : clears (I ^ n) (u ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact clears_one
  | succ n ih => rw [pow_succ, pow_succ]; exact clears_mul ih hI

/-- Multiplying the target by the weighted inverse-ideal elements leaves
an algebraic integer, even when the individual ideals are not principal. -/
theorem residualIntegral [NumberField K] {E : ℕ} (I : Fin E → Ideal (𝓞 K))
    (u : Fin E → K) (a : 𝓞 K)
    (eq : ∏ j, I j ^ powIdx j = Ideal.span {a})
    (good : ∀ j (x : 𝓞 K), x ∈ I j → IsIntegral ℤ ((x:K) * u j)) :
    IsIntegral ℤ ((a:K) * ∏ j, u j ^ powIdx j) := by
  have aux (s : Finset (Fin E)) :
      clears (∏ j ∈ s, I j ^ powIdx j) (∏ j ∈ s, u j ^ powIdx j) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact clears_one
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      exact clears_mul (clears_pow (good j) _) ih
  apply aux Finset.univ a
  rw [eq]
  exact Ideal.subset_span (Set.mem_singleton a)

#print axioms residualIntegral
end Granville
