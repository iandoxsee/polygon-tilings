import InertiaReduction
import Mathlib.LinearAlgebra.LinearIndependent.Basic

namespace Granville.OddCore
open InertiaReduction

variable {F T : Type*} [Field F] [Group T] [Fintype T]

/-- A finite, faithful action on a field. The sum proof works even when
the group order vanishes in the field. -/
theorem coboundary (act : T →* (F ≃+* F)) (faithful : Function.Injective act)
    (c : T → F) (hc : ∀ g, c g ≠ 0)
    (h : ∀ g i, c (g*i) = c g * act g (c i)) :
    ∃ a : F, a ≠ 0 ∧ ∀ g, c g * act g a = a := by
  classical
  have lin : LinearIndependent F (fun g : T => (act g : F → F)) :=
    LinearIndependent.comp (ι' := T) (linearIndependent_monoidHom F F)
      (fun g => (act g).toRingHom.toMonoidHom)
      (by
        intro a b e
        apply faithful
        ext z
        exact DFunLike.congr_fun e z)
  let f := Finsupp.linearCombination F (fun g : T => (act g : F → F))
      (Finsupp.equivFunOnFinite.symm c)
  have hf : f ≠ 0 := by
    intro e
    have w := linearIndependent_iff.mp lin _ e
    exact hc 1 (DFunLike.congr_fun w 1)
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := not_forall.mp (fun e => hf (funext e))
  have val : f x = ∑ i : T, c i * act i x := by
    simp [f, Finsupp.linearCombination, Finsupp.sum_fintype]
  refine ⟨f x,hx,?_⟩
  intro g
  rw [val,map_sum,Finset.mul_sum]
  refine Fintype.sum_bijective (fun i => g*i) (Group.mulLeft_bijective g) _ _ ?_
  intro i
  rw [map_mul, h, mul_assoc, map_mul]
  rfl

/-- Any difference by a commuting automorphism of a T-fixed square
class has a representative fixed as a field element. -/
theorem descend (act : T →* (F ≃+* F)) (faithful : Function.Injective act)
    (k : F ≃+* F) (comm : ∀ g x, act g (k x) = k (act g x))
    (w : F) (hw : w ≠ 0) (fixed : ∀ g, ∃ b : F, b^2 = act g w / w) :
    ∃ y a : F, y ≠ 0 ∧ a ≠ 0 ∧ (∀ g, act g y = y) ∧ y = w / k w * a^2 := by
  choose b hb using fixed
  have bn (g) : b g ≠ 0 := by
    have t := div_ne_zero ((map_ne_zero_iff _ (act g).injective).mpr hw) hw
    rw [← hb] at t
    exact fun e => t (by rw [e]; simp)
  have kw : k w ≠ 0 := (map_ne_zero_iff _ k.injective).mpr hw
  let c := fun g => b g / k (b g)
  have cn (g) : c g ≠ 0 :=
    div_ne_zero (bn g) ((map_ne_zero_iff _ k.injective).mpr (bn g))
  obtain ⟨a,ha,h⟩ := coboundary act faithful c cn (quotient_cocycle act k comm w hw b hb)
  refine ⟨w / k w * a^2,a,mul_ne_zero (div_ne_zero hw kw) (pow_ne_zero _ ha),ha,?_,rfl⟩
  intro g
  have kg : k (act g w) ≠ 0 := (map_ne_zero_iff _ k.injective).mpr
    ((map_ne_zero_iff _ (act g).injective).mpr hw)
  have m : act g (w / k w) = w / k w * (c g)^2 := by
    dsimp [c]
    rw [map_div₀, comm, div_pow, ← map_pow, hb, map_div₀]
    field_simp
  rw [map_mul, m, map_pow, mul_assoc, ← mul_pow, h]

#print axioms coboundary
#print axioms descend
end Granville.OddCore
