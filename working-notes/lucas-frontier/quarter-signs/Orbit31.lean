import Recovery31
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

namespace Granville.Split31
open LayerPrimitive Audit27 Audit28 ExceptionAudit

variable {ι : Type} {K : Type} [Field K]

def term (a b t w : K) := a / w + b*w - 2*t

lemma root_of_zero {a b t w : K} (rel : a*b=t^2) (unit : w≠0)
    (h : term a b t w=0) : a = t*w := by
  have aux : a + b*w^2 - 2*t*w=0 := by
    unfold term at h
    have z := congrArg (· * w) h
    rw [sub_mul,add_mul,div_mul_cancel₀ _ unit,zero_mul] at z
    linear_combination z
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  linear_combination a * aux - w^2 * rel

/-- The two products cannot both vanish in a common residue field. -/
lemma disjoint_reduction (I J : Finset ι) (dis : Disjoint I J)
    (a b t : K) (w : ι → K) (rel : a*b=t^2) (ut : t≠0)
    (uw : ∀ i, w i≠0) (inj : Function.Injective w)
    (x : (∏ i ∈ I, term a b t (w i))=0)
    (y : (∏ j ∈ J, term a b t (w j))=0) : False := by
  obtain ⟨i,hi,z⟩ := Finset.prod_eq_zero_iff.mp x
  obtain ⟨j,hj,v⟩ := Finset.prod_eq_zero_iff.mp y
  have e : i=j := inj (mul_left_cancel₀ ut
    ((root_of_zero rel (uw i) z).symm.trans (root_of_zero rel (uw j) v)))
  exact Finset.disjoint_left.mp dis hi (e.symm ▸ hj)

theorem from_reductions {X Y T : ℕ} {I J : Finset ι} (dis : Disjoint I J)
    (k : ℕ → Type) [∀ p, Field (k p)]
    (red : ∀ p : ℕ, Nat.Prime p → p ∣ T →
      ∃ (a b t : k p) (w : ι → k p), a*b=t^2 ∧ t≠0 ∧ (∀ i, w i≠0) ∧
        Function.Injective w ∧
        (p ∣ X → (∏ i ∈ I, term a b t (w i))=0) ∧
        (p ∣ Y → (∏ j ∈ J, term a b t (w j))=0)) : Separated X Y T := by
  intro p hp dv x y
  obtain ⟨a,b,t,w,r,u,v,f,h,g⟩ := red p hp dv
  exact disjoint_reduction I J dis a b t w r u v f (h x) (g y)

#print axioms root_of_zero
#print axioms disjoint_reduction
#print axioms from_reductions
end Granville.Split31
