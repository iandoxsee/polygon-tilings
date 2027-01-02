import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Field.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Granville.QuadraticLift
variable {K : Type*} [Field K] (τ : RingEquiv K K)
  (invol : ∀ x, τ (τ x) = x) (moves : ∃ x, τ x ≠ x)
include invol moves

/-- Quadratic Hilbert 90, including the exceptional value -1. -/
theorem ratio (u : K) (norm : u * τ u = 1) :
    ∃ a : K, a ≠ 0 ∧ τ a = u * a := by
  by_cases h : 1 + τ u = 0
  · have e := congrArg τ h
    rw [map_add,map_one,invol,map_zero] at e
    have hu : u = -1 := eq_neg_of_add_eq_zero_right e
    obtain ⟨x,hx⟩ := moves
    refine ⟨τ x-x,sub_ne_zero.mpr hx,?_⟩
    rw [map_sub,invol,hu]
    ring
  · refine ⟨1+τ u,h,?_⟩
    rw [map_add,map_one,invol,mul_add,mul_one,norm,add_comm]

/-- Every difference by a commuting automorphism of a fixed square
    class is represented by an element in the fixed field. -/
theorem descend (σ : RingEquiv K K) (comm : ∀ x, τ (σ x) = σ (τ x))
    (z t : K) (hz : z ≠ 0) (ht : t ≠ 0) (square : τ z = z*t^2) :
    ∃ a : K, a ≠ 0 ∧ τ ((z/σ z)/a^2) = (z/σ z)/a^2 := by
  have norm : (t*τ t)^2=1 := by
    apply mul_left_cancel₀ hz
    calc
      _ = (z*t^2)*(τ t)^2 := by ring
      _ = τ (τ z) := by rw [← square,show τ (τ z) = τ (z*t^2) from congrArg τ square,map_mul,map_pow]
      _ = z*1 := by rw [invol,mul_one]
  have sign : σ (t*τ t) = t*τ t := by
    rcases sq_eq_one_iff.mp norm with h|h <;> simp [h]
  have hnorm : (t/σ t)*τ (t/σ t) = 1 := by
    rw [map_div₀,comm,div_mul_div_comm,← map_mul,sign,div_self]
    exact mul_ne_zero ht (by simpa using ht)
  obtain ⟨a,ha,eq⟩ := ratio τ invol moves _ hnorm
  refine ⟨a,ha,?_⟩
  have hs : σ t ≠ 0 := by simpa using ht
  have hx : σ z ≠ 0 := by simpa using hz
  rw [map_div₀,map_pow,eq,map_div₀,comm,square,map_mul,map_pow]
  field_simp

#print axioms ratio
#print axioms descend
end Granville.QuadraticLift
