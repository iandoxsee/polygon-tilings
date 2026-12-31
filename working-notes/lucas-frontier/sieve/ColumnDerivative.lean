import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Sign correlation and the extra weighted reading in column-derivative.md.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.ColumnDerivative
variable {G K : Type*} [CommGroup G] [Fintype G] [Field K]

theorem shift (χ : G →* K) (τ S : G → K)
    (add : ∀ a b, τ (a*b) = τ a + τ b)
    (zero : (∑ x, χ x * S x) = 0) (j : G) :
    (∑ g, τ g * χ g * S (g*j)) =
      (∑ x, τ x * χ x * S x) * χ j⁻¹ := by
  rw [Finset.sum_mul]
  have h : (∑ x, τ j * (χ x * S x) * χ j⁻¹) = 0 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum,zero,mul_zero,zero_mul]
  rw [← sub_zero (∑ x, τ x * χ x * S x * χ j⁻¹), ← h, ← Finset.sum_sub_distrib]
  exact Fintype.sum_equiv (Equiv.mulRight j) _ _ (fun g => by
    change τ g * χ g * S (g*j) = τ (g*j) * χ (g*j) * S (g*j) * χ j⁻¹ - τ j * (χ (g*j) * S (g*j)) * χ j⁻¹
    rw [add]
    have e : χ (g*j) * χ j⁻¹ = χ g := by rw [← map_mul,mul_inv_cancel_right]
    calc
      _ = τ g * (χ (g*j) * χ j⁻¹) * S (g*j) := by rw [e]
      _ = _ := by ring)

/-- Orthogonality against all translates forces the inverse-character
reading of the product signs to vanish, even if the two columns are nonzero. -/
theorem detect {I : Type*} [Fintype I] (χ : G →* K) (τ S : G → K)
    (add : ∀ a b, τ (a*b) = τ a + τ b)
    (zero : (∑ x, χ x * S x) = 0)
    (slope : (∑ x, τ x * χ x * S x) ≠ 0)
    (π : I → G) (V : I → K)
    (corr : ∀ g, (∑ i, V i * S (g * π i)) = 0) :
    (∑ i, χ (π i)⁻¹ * V i) = 0 := by
  have h : (∑ g, τ g * χ g * ∑ i, V i * S (g * π i)) = 0 := by
    simp [corr]
  simp_rw [Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  have eq : (∑ x, τ x * χ x * S x) * (∑ i, χ (π i)⁻¹ * V i) = 0 := by
    rw [Finset.mul_sum, ← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, ← shift χ τ S add zero, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro g _
    ring
  exact (mul_eq_zero.mp eq).resolve_left slope

#print axioms detect
end FirstPrimes.ColumnDerivative
