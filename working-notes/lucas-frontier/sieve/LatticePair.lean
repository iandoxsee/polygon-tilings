import LatticeIdeal
import FirstPrimes.PowerBasis
import Mathlib.RingTheory.PowerBasis

/-! Realization of the integral lattice comparison at two.
Ian Doxsee used Astra 6.3 extensively. -/
noncomputable section
namespace LatticeIdeal
open Module Matrix

variable {R : Type} [CommRing R] {a d y m : R} {n : ℕ}

/-- A symmetric matrix with unit determinant represents a perfect pairing. -/
theorem perfect_gram (L : R →ₗ[ℤ] ℤ) (e : Basis (Fin n) ℤ R)
    (unit : IsUnit (gram (B L) e).det) : Function.Bijective (B L) := by
  let G := gram (B L) e
  constructor
  · intro x z h
    have eq : G *ᵥ (e.equivFun x) = G *ᵥ (e.equivFun z) := by
      ext i
      rw [gram_mul,gram_mul,B_symm _ _ x,B_symm _ _ z,h]
    have k := congrArg (fun w => G⁻¹ *ᵥ w) eq
    dsimp only at k
    rw [mulVec_mulVec,mulVec_mulVec,nonsing_inv_mul G unit,one_mulVec,one_mulVec] at k
    exact e.equivFun.injective k
  · intro f
    obtain ⟨v,hv⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det G).mpr unit)) (fun i => f (e i))
    refine ⟨e.equivFun.symm v, e.ext ?_⟩
    intro i
    rw [B_symm,←gram_mul,e.equivFun.apply_symm_apply]
    exact congrFun hv i

def top [Nontrivial R] (p : PowerBasis ℤ R) : R →ₗ[ℤ] ℤ :=
  p.basis.coord ⟨p.dim-1,by have := p.dim_pos;omega⟩

/-- In the power basis the product pairing has a unit anti-diagonal. -/
theorem perfect_top [Nontrivial R] (p : PowerBasis ℤ R) :
    Function.Bijective (B (top p)) := by
  apply perfect_gram _ p.basis
  apply (FirstPrimes.PowerBasis.anti _ 1 ?_).isUnit_iff.mpr
  · simp
  intro i j h
  change top p (p.basis i*p.basis j) = _
  rw [p.basis_eq_pow i,p.basis_eq_pow j,←pow_add,
    ←show p.basis ⟨i.val+j.val,h⟩=p.gen^(i.val+j.val) from p.basis_eq_pow _]
  unfold top
  rw [Basis.coord_apply,Basis.repr_self_apply]
  split_ifs <;> simp_all only [Fin.ext_iff] <;> omega

private theorem square_parity (z : ℤ) : z*z ≡ z [ZMOD 2] := by
  unfold Int.ModEq
  rw [Int.mul_emod]
  rcases (show z%2=0 ∨ z%2=1 by omega) with h|h <;> rw [h] <;> decide

private theorem cross (L : R →ₗ[ℤ] ℤ) (m x z : R) :
    L (m*x^2) + L (m*z^2) ≡ L (m*(x+z)^2) [ZMOD 2] := by
  rw [show m*(x+z)^2 = m*x^2 + m*z^2 + (2:ℤ) • (m*x*z) by
    rw [zsmul_eq_mul];push_cast;ring,map_add,map_add,map_smul,smul_eq_mul]
  unfold Int.ModEq
  omega

/-- The quadratic functional becomes linear on reduction modulo two.
Choose an integral dual vector without solving a congruence system. -/
theorem dual (L : R →ₗ[ℤ] ℤ) (perfect : Function.Bijective (B L))
    (c : Basis (Fin n) ℤ R) (m : R) :
    ∃ Y : R, ∀ x, L (Y*x) ≡ L (m*x^2) [ZMOD 2] := by
  obtain ⟨Y,hY⟩ := perfect.2 (c.constr ℤ (fun i => L (m*(c i)^2)))
  have single (i) (z : ℤ) : L (Y*(z • c i)) ≡ L (m*(z • c i)^2) [ZMOD 2] := by
    have eq : L (Y*c i) = L (m*(c i)^2) := by
      change B L Y (c i) = _
      rw [hY,Basis.constr_basis]
    rw [mul_smul_comm,map_smul,eq,show m*(z • c i)^2 = (z*z) • (m*(c i)^2) by
      simp only [zsmul_eq_mul,Int.cast_mul];ring,map_smul,smul_eq_mul,smul_eq_mul]
    exact (square_parity z).symm.mul_right _
  refine ⟨Y,?_⟩
  intro x
  let v := fun i => c.repr x i • c i
  have part (s : Finset (Fin n)) :
      L (Y * ∑ i ∈ s, v i) ≡ L (m*(∑ i ∈ s, v i)^2) [ZMOD 2] := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s h ih =>
      rw [Finset.sum_insert h,mul_add,map_add]
      exact ((single i _).add ih).trans (cross L m (v i) _)
  have all := part Finset.univ
  rw [show (∑ i, v i) = x from c.sum_repr x] at all
  exact all

theorem gram_norm (L : R →ₗ[ℤ] ℤ) (c : Basis (Fin n) ℤ R) (Y : R) :
    (gram (B L) c *ᵥ (c.equivFun Y)) ⬝ᵥ (c.equivFun Y) = L (Y^2) := by
  calc
    _ = B L (∑ i, c.repr Y i • c i) Y := by
      rw [map_sum,LinearMap.sum_apply]
      simp only [dotProduct,gram_mul,map_smul,
        LinearMap.smul_apply,smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Basis.equivFun_apply,mul_comm]
    _ = _ := by rw [c.sum_repr,B_apply,sq]


private theorem pair_raw (L : R →ₗ[ℤ] ℤ) (sq : a*d=y^2) (hm : a=1+2*m)
    (x z : J a y) (p q : R) (u v : ℤ)
    (ex : (x:R)=u • p) (ez : (z:R)=v • q) (hu : Odd u) (hv : Odd v) :
    L (p*q) ≡ L (divprod sq x z) [ZMOD 2] := by
  have rel : (u*v) • (p*q) = divprod sq x z + (2:ℤ) • (m * divprod sq x z) := by
    have f := divprod_spec sq x z
    rw [ex,ez] at f
    conv at f => lhs; lhs; rw [hm]
    simp only [zsmul_eq_mul,Int.cast_mul,Int.cast_ofNat] at f ⊢
    linear_combination -f
  have g := congrArg L rel
  rw [map_smul,map_add,map_smul,smul_eq_mul,smul_eq_mul] at g
  have h : u*v ≡ 1 [ZMOD 2] := Int.odd_iff.mp (hu.mul hv)
  have e := h.mul_right (L (p*q))
  rw [one_mul,g] at e
  unfold Int.ModEq at *
  omega

private theorem diag_raw (L : R →ₗ[ℤ] ℤ) (sq : a*d=y^2) (hm : a=1+2*m)
    (x : J a y) (p : R) (u : ℤ) (ex : (x:R)=u • p) (hu : Odd u) :
    L (p*p) + 2 * L (m*p^2) ≡ L (divprod sq x x) [ZMOD 4] := by
  obtain ⟨r,hr⟩ := hu
  let k := divprod sq x x
  let w := ((r*r+r) • (a*p^2)) - (m+m^2)*k
  have rel : k = p*p + (2:ℤ) • (m*p^2) + (4:ℤ) • w := by
    have f : a*k = (x:R)*(x:R) := divprod_spec sq x x
    rw [ex,hr,hm] at f
    unfold w
    rw [hm]
    simp only [zsmul_eq_mul,Int.cast_mul,Int.cast_ofNat,Int.cast_add,Int.cast_one] at f ⊢
    linear_combination (1+2*m)*f
  have g := congrArg L rel
  rw [map_add,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at g
  change _ ≡ L k [ZMOD 4]
  rw [g]
  unfold Int.ModEq
  omega

variable [IsDomain R]
variable (L : R →ₗ[ℤ] ℤ) (ha : a ≠ 0) (sq : a*d=y^2) (hm : a=1+2*m)
    (c : Basis (Fin n) ℤ R) (b : Basis (Fin n) ℤ (J a y)) (t : Fin n → ℤ)
    (incl : ∀ i, (b i : R) = t i • c i) (odd : ∀ i, Odd (t i))
include hm incl odd

theorem pair (i j) :
    gram (B L) c i j ≡ gram (H L ha sq) b i j [ZMOD 2] :=
  pair_raw L sq hm _ _ _ _ _ _ (incl i) (incl j) (odd i) (odd j)

theorem diag (Y : R) (hY : ∀ x, L (Y*x) ≡ L (m*x^2) [ZMOD 2]) (i) :
    gram (B L) c i i + 2 * (gram (B L) c *ᵥ c.equivFun Y) i ≡
      gram (H L ha sq) b i i [ZMOD 4] := by
  rw [gram_mul,B_symm _ _ Y,B_apply]
  apply Int.ModEq.trans _ (diag_raw L sq hm (b i) (c i) (t i) (incl i) (odd i))
  have e := hY (c i)
  change L (c i*c i)+_ ≡ _ [ZMOD 4]
  unfold Int.ModEq at *
  omega

#print axioms perfect_top
#print axioms dual
#print axioms gram_norm
#print axioms pair
#print axioms diag
end LatticeIdeal
