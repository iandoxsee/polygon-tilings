import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! The last linear step of outside-pair.md. Arithmetic input is explicit.
Ian Doxsee used Astra 6.3 extensively. -/
namespace FirstPrimes.OutsidePair
variable {G K : Type*} [CommGroup G] [Fintype G] [Field K]
def read (χ : G →* K) (f : G → K) : K := ∑ g : G, χ g * f g

theorem shift (χ : G →* K) (f : G → K) (a : G) :
    χ a * read χ (fun g => f (a*g)) = read χ f := by
  unfold read
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun g => by
    change χ a * (χ g * f (a*g)) = χ (a*g) * f (a*g)
    rw [map_mul, mul_assoc])

omit [Fintype G] in
theorem nonzero (χ : G →* K) (a : G) : χ a ≠ 0 := by
  intro h
  have hh := map_mul χ a a⁻¹
  rw [mul_inv_cancel, map_one, h, zero_mul] at hh
  exact one_ne_zero hh

/-- S contains the two columns. Each orbit of real embeddings contributes a
scalar multiple of a translate of one column. The finite row moves by a or b. -/
theorem obstruction {I : Type*} [Fintype I] (χ : G →* K)
    (S : Bool → G → K) (T : G → K) (a b : G)
    (col : I → Bool) (x : I → G) (w : I → K)
    (hS : ∀ j, read χ (S j) = 0) (hT : read χ T ≠ 0)
    (hab : χ a ≠ χ b)
    (eqn : ∀ g, T (a*g) - T (b*g) = ∑ i, w i * S (col i) (x i*g)) :
    False := by
  have van (i : I) : read χ (fun g => S (col i) (x i*g)) = 0 := by
    exact (mul_eq_zero.mp ((shift χ (S (col i)) (x i)).trans
      (hS (col i)))).resolve_left (nonzero χ _)
  have e : read χ (fun g => T (a*g)) = read χ (fun g => T (b*g)) := by
    apply sub_eq_zero.mp
    unfold read
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, eqn, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    simp_rw [mul_left_comm (χ _) (w i)]
    rw [← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (van i)
  have ha := shift χ T a
  rw [e] at ha
  have hz : read χ (fun g => T (b*g)) ≠ 0 := by
    intro hb
    rw [hb, mul_zero] at ha
    exact hT ha.symm
  exact hab (mul_right_cancel₀ hz (ha.trans (shift χ T b).symm))

#print axioms obstruction
end FirstPrimes.OutsidePair
