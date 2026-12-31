import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The square root of a principal ideal from a coprime factorization.
No ideal factorization, class group or integral closure assumption is needed.
Ian Doxsee used Astra 6.3 extensively. -/
noncomputable section
namespace LatticeIdeal
open Module Matrix

variable {R : Type} [CommRing R] {a d y m : R}

def J (a y : R) : Submodule ℤ R :=
  (Ideal.span ({a,y} : Set R)).restrictScalars ℤ

theorem mem {x : R} : x ∈ J a y ↔ ∃ u v, u*a+v*y=x :=
  Ideal.mem_span_pair

theorem times_a (a y x : R) : a*x ∈ J a y :=
  mem.mpr ⟨x,0,by ring⟩

theorem times_y (a y x : R) : y*x ∈ J a y :=
  mem.mpr ⟨0,x,by ring⟩

/-- A Smith basis has all elementary divisors odd. In fact it suffices
that multiplication by a is identity modulo two. -/
theorem bases [IsDomain R] {n : ℕ} (e : Basis (Fin n) ℤ R) (ha : a ≠ 0) (y : R)
    (hm : a=1+2*m) :
    ∃ (c : Basis (Fin n) ℤ R) (b : Basis (Fin n) ℤ (J a y)) (t : Fin n → ℤ),
      (∀ i, (b i : R) = t i • c i) ∧ (∀ i, Odd (t i)) := by
  have ne : Ideal.span ({a,y} : Set R) ≠ ⊥ := by
    intro h
    have f : a ∈ Ideal.span ({a,y} : Set R) := Ideal.subset_span (by simp)
    exact ha (Ideal.mem_bot.mp (h ▸ f))
  have rk : finrank ℤ (J a y) = finrank ℤ R := Ideal.finrank_eq_finrank e _ ne
  let c := Submodule.smithNormalFormTopBasis e rk
  let b := Submodule.smithNormalFormBotBasis e rk
  let t := Submodule.smithNormalFormCoeffs e rk
  have eq (i) : (b i : R) = t i • c i := Submodule.smithNormalFormBotBasis_def e rk i
  refine ⟨c,b,t,eq,?_⟩
  intro i
  have coord : (c.coord i).comp (J a y).subtype = t i • b.coord i := by
    apply b.ext
    intro j
    change c.coord i (b j : R) = t i • b.coord i (b j)
    rw [eq,map_smul,Basis.coord_apply,Basis.coord_apply,Basis.repr_self_apply,
      Basis.repr_self_apply]
    by_cases h : j=i <;> simp [h]
  let x : J a y := ⟨a * c i,times_a a y _⟩
  have rel : c.coord i (a*c i) = t i * b.coord i x :=
    DFunLike.congr_fun coord x
  have r : a*c i = c i + (2:ℤ) • (m*c i) := by rw [hm,zsmul_eq_mul];push_cast;ring
  rw [r,map_add,map_smul,show c.coord i (c i) = 1 by simp [Basis.coord_apply],
    smul_eq_mul] at rel
  have o : t i * b.coord i x % 2 = 1 := by omega
  rw [Int.mul_emod] at o
  rw [Int.odd_iff]
  by_contra h
  rw [show t i%2 = 0 by omega,zero_mul] at o
  contradiction

theorem divides (sq : a*d=y^2) (x z : J a y) : a ∣ (x:R)*(z:R) := by
  obtain ⟨p,q,h⟩ := mem.mp x.property
  obtain ⟨r,s,k⟩ := mem.mp z.property
  refine ⟨p*r*a+(p*s+q*r)*y+q*s*d,?_⟩
  rw [←h,←k]
  linear_combination -q*s*sq

def divprod (sq : a*d=y^2) (x z : J a y) : R :=
  Classical.choose (divides sq x z)

theorem divprod_spec (sq : a*d=y^2) (x z : J a y) :
    a*divprod sq x z=(x:R)*(z:R) :=
  (Classical.choose_spec (divides sq x z)).symm

def B (L : R →ₗ[ℤ] ℤ) : R →ₗ[ℤ] R →ₗ[ℤ] ℤ :=
  (L.compRight ℤ).comp (LinearMap.mul ℤ R)

theorem B_apply (L : R →ₗ[ℤ] ℤ) (x z : R) : B L x z=L (x*z) := rfl

variable [IsDomain R]

def quotient (ha : a ≠ 0) (sq : a*d=y^2) : J a y →ₗ[ℤ] J a y →ₗ[ℤ] R :=
  LinearMap.mk₂ ℤ (divprod sq)
    (by
      intro x z w
      apply mul_left_cancel₀ ha
      rw [mul_add,divprod_spec,divprod_spec,divprod_spec,Submodule.coe_add,add_mul])
    (by
      intro n x z
      apply mul_left_cancel₀ ha
      rw [mul_smul_comm,divprod_spec,divprod_spec,Submodule.coe_smul_of_tower,smul_mul_assoc])
    (by
      intro x z w
      apply mul_left_cancel₀ ha
      rw [mul_add,divprod_spec,divprod_spec,divprod_spec,Submodule.coe_add,mul_add])
    (by
      intro n x z
      apply mul_left_cancel₀ ha
      rw [mul_smul_comm,divprod_spec,divprod_spec,Submodule.coe_smul_of_tower,mul_smul_comm])

def H (L : R →ₗ[ℤ] ℤ) (ha : a ≠ 0) (sq : a*d=y^2) :
    J a y →ₗ[ℤ] J a y →ₗ[ℤ] ℤ :=
  (L.compRight ℤ).comp (quotient ha sq)

theorem H_apply (L : R →ₗ[ℤ] ℤ) (ha : a ≠ 0) (sq : a*d=y^2) (x z : J a y) :
    H L ha sq x z=L (divprod sq x z) := rfl

theorem H_symm (L : R →ₗ[ℤ] ℤ) (ha : a ≠ 0) (sq : a*d=y^2) (x z : J a y) :
    H L ha sq x z=H L ha sq z x := by
  rw [H_apply,H_apply]
  apply congrArg L
  apply mul_left_cancel₀ ha
  rw [divprod_spec,divprod_spec,mul_comm]

/-- Extract the two restrictions of an integral functional. Relations
between generators force its representatives to lie in the correct ideal. -/
theorem H_surjective (L : R →ₗ[ℤ] ℤ) (perfect : Function.Bijective (B L))
    (ha : a ≠ 0) (sq : a*d=y^2) (co : IsCoprime a d) :
    Function.Surjective (H L ha sq) := by
  intro f
  let A := (LinearMap.mul ℤ R a).codRestrict (J a y) (times_a a y)
  let Y := (LinearMap.mul ℤ R y).codRestrict (J a y) (times_y a y)
  obtain ⟨p,hp⟩ := perfect.2 (f.comp A)
  obtain ⟨q,hq⟩ := perfect.2 (f.comp Y)
  have pval (x : R) : L (p*x) = f (A x) := DFunLike.congr_fun hp x
  have qval (x : R) : L (q*x) = f (Y x) := DFunLike.congr_fun hq x
  have py : p*y=q*a := by
    apply perfect.1
    ext x
    rw [B_apply,B_apply,mul_assoc,mul_assoc,pval,qval]
    apply congrArg f
    apply Subtype.ext
    change a*(y*x)=y*(a*x)
    ring
  have pd : p*d=q*y := by
    apply perfect.1
    ext x
    rw [B_apply,B_apply,mul_assoc,mul_assoc,pval,qval]
    apply congrArg f
    apply Subtype.ext
    change a*(d*x)=y*(y*x)
    rw [←mul_assoc,sq,pow_two,mul_assoc]
  obtain ⟨u,v,h⟩ := co
  have pm : p ∈ J a y := by
    apply mem.mpr
    refine ⟨u*p,v*q,?_⟩
    linear_combination p*h - v*pd
  let P : J a y := ⟨p,pm⟩
  refine ⟨P,?_⟩
  ext x
  obtain ⟨r,s,hr⟩ := mem.mp x.property
  have ex : x=A r+Y s := by
    apply Subtype.ext
    change (x:R)=a*r+y*s
    rw [←hr,mul_comm a,mul_comm y]
  have dv : divprod sq P x=p*r+q*s := by
    apply mul_left_cancel₀ ha
    rw [divprod_spec,←hr]
    change p*(r*a+s*y) = a*(p*r+q*s)
    linear_combination s*py
  rw [H_apply,dv,map_add,pval,qval,←map_add,←ex]

omit [IsDomain R] in
theorem B_unit_twist (L : R →ₗ[ℤ] ℤ) (perfect : Function.Bijective (B L))
    {v : R} (hv : IsUnit v) :
    Function.Bijective (B (L.comp (LinearMap.mul ℤ R v))) := by
  have h : B (L.comp (LinearMap.mul ℤ R v)) = (B L).comp (LinearMap.mul ℤ R v) := by
    ext x z
    change L (v*(x*z)) = L (v*x*z)
    rw [mul_assoc]
  rw [h]
  exact perfect.comp ⟨fun _ _ g => hv.mul_right_inj.mp g,fun x => by obtain ⟨z,hz⟩ := hv.dvd (a := x); exact ⟨z,hz.symm⟩⟩

section Gram
variable {M : Type} [AddCommGroup M] {n : ℕ}

def gram (F : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (e : Basis (Fin n) ℤ M) : Matrix (Fin n) (Fin n) ℤ :=
  of fun i j => F (e i) (e j)

theorem gram_mul (F : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (e : Basis (Fin n) ℤ M)
    (x : M) (i) : (gram F e *ᵥ (e.equivFun x)) i = F (e i) x := by
  calc
    _ = F (e i) (∑ j, e.repr x j • e j) := by
      rw [map_sum];simp [gram,mulVec,dotProduct,mul_comm]
    _ = _ := by rw [e.sum_repr]

theorem gram_unit (F : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (e : Basis (Fin n) ℤ M)
    (sym : ∀ x z, F x z = F z x) (perf : Function.Surjective F) :
    IsUnit (gram F e).det := by
  apply (isUnit_iff_isUnit_det _).mp
  apply mulVec_surjective_iff_isUnit.mp
  intro z
  obtain ⟨x,hx⟩ := perf (e.constr ℤ z)
  refine ⟨e.equivFun x,?_⟩
  ext i
  rw [gram_mul,sym,hx,Basis.constr_basis]

theorem gram_sym (F : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (e : Basis (Fin n) ℤ M)
    (sym : ∀ x z, F x z = F z x) : (gram F e)ᵀ=gram F e := by
  ext i j
  exact sym _ _
end Gram

omit [IsDomain R] in
theorem B_symm (L : R →ₗ[ℤ] ℤ) (x z : R) : B L x z=B L z x := by
  rw [B_apply,B_apply,mul_comm]

omit [IsDomain R] in
theorem gram_B_unit {n : ℕ} (L : R →ₗ[ℤ] ℤ) (perfect : Function.Bijective (B L))
    (c : Basis (Fin n) ℤ R) : IsUnit (gram (B L) c).det :=
  gram_unit _ _ (B_symm L) perfect.2

theorem gram_H_unit {n : ℕ} (L : R →ₗ[ℤ] ℤ) (perfect : Function.Bijective (B L))
    (ha : a ≠ 0) (sq : a*d=y^2) (co : IsCoprime a d) (b : Basis (Fin n) ℤ (J a y)) :
    IsUnit (gram (H L ha sq) b).det :=
  gram_unit _ _ (H_symm L ha sq) (H_surjective L perfect ha sq co)

#print axioms bases
#print axioms gram_H_unit
end LatticeIdeal
