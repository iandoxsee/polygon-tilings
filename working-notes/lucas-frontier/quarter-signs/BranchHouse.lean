import Mathlib.NumberTheory.NumberField.House
import CollapseHeight

namespace Granville
open NumberField
variable {K : Type} [Field K] [NumberField K]

/-- At an occupied sign pattern a leading term outweighing the tail
    prevents accidental vanishing. At all embeddings the scaled value
    is small. Integrality now gives the quadratic bound in Y. -/
theorem branchHouse (z : 𝓞 K) (X Y C : ℝ) (t : ℕ) (pt : 0<t)
    (cx : 0 ≤ C) (xp : 0 ≤ X)
    (upper : ∀ σ : K →+* ℂ, ‖σ (z:K)‖ * X^t ≤ (C * Y^2)^t)
    (σ : K →+* ℂ) (lead rem a : ℂ) (na : a ≠ 0)
    (eval : σ (z:K) = a * (lead + rem)) (gap : ‖rem‖ < ‖lead‖) :
    X ≤ C * Y^2 := by
  have nz : z ≠ 0 := by
    intro h
    have u : σ (z:K) = 0 := by simp [h]
    rw [eval] at u
    have h0 := (mul_eq_zero.mp u).resolve_left na
    have e := eq_neg_of_add_eq_zero_left h0
    rw [e,norm_neg] at gap
    exact gap.false
  obtain ⟨τ,lo⟩ := NumberField.exists_conjugate_one_le_norm nz
  have le := (le_mul_of_one_le_left (pow_nonneg xp t) lo).trans (upper τ)
  exact le_of_not_gt fun h => (pow_lt_pow_left₀ h (by positivity) pt.ne').not_ge le

/-- Numerical shape of the symmetric Laurent coefficient system. -/
theorem jetRoom {R E L t : ℕ} (ep : 0<E) (capacity : 8*R ≤ E) :
    2*(R*(2*t)*(2*L+1)) < E*(t+1)*(L+1) := by
  have size := Nat.mul_le_mul_right ((t+1)*(L+1)) capacity
  have pos : 0 < E*(L+1) := by positivity
  nlinarith [Nat.mul_le_mul_right (t*(L+1)) capacity]

#print axioms branchHouse
#print axioms jetRoom
end Granville
