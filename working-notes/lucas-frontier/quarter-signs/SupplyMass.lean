import LocalDimension
namespace Granville
open Finset

/-- Finite step of Section 5 of large-divisor-supply.md.
The mass w is bounded by the actual log-product W. The target T can
vary with the modulus. The hypotheses on the sums are analytic inputs. -/
theorem suppliedMass (I : Finset ℕ) (w W T : ℕ → ℝ) (X H : ℝ)
    (nonneg : ∀ p ∈ I, 0 ≤ T p)
    (product : ∀ p ∈ I, w p ≤ W p)
    (price : ∀ p ∈ I, w p ≤ H)
    (total : 2 * X ≤ ∑ p ∈ I, w p) (cost : ∑ p ∈ I, T p ≤ X) :
    X ≤ ((I.filter (fun p => T p < W p)).card : ℝ) * H := by
  have point : ∀ p ∈ I, w p ≤ T p + (if T p < W p then H else 0) := by
    intro p hp
    split
    · exact (price p hp).trans (le_add_of_nonneg_left (nonneg p hp))
    · rename_i no
      rw [add_zero]
      exact (product p hp).trans (le_of_not_gt no)
  have a := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at a
  linarith only [total,cost,a]

#print axioms suppliedMass
end Granville

