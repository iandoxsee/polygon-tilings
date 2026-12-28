import FirstPrimes.IntegralQR
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.AlgebraMap

noncomputable section
namespace FirstPrimes.PowerBasis
open Matrix Polynomial FirstPrimes.Inertia FirstPrimes.Border
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Z (ι : Type) := Matrix ι ι ℤ
abbrev liftR {R : Type} [CommRing R] (T : Z ι) := (Int.castRingHom R).mapMatrix T

theorem eval_left {R : Type} [CommRing R] (T : Z ι) (U : Matrix ι ι R) (θ : ι → R)
    (h : U * liftR T = diagonal θ * U) (p : ℤ[X]) :
    U * liftR (aeval T p) = diagonal (fun i => aeval (θ i) p) * U := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C,algebraMap_int_eq,Int.coe_castRingHom,liftR,map_intCast]
    rw [← Int.cast_comm]
    congr 1
  | add p q hp hq =>
    simp only [map_add,Matrix.mul_add,hp,hq,← Matrix.add_mul]
    rw [← diagonal_add]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    generalize C a * X ^ n = q at *
    simp only [map_mul,aeval_X,← Matrix.mul_assoc,ih]
    rw [Matrix.mul_assoc,h,← Matrix.mul_assoc,diagonal_mul_diagonal]

theorem eval_right {R : Type} [CommRing R] (T : Z ι) (U : Matrix ι ι R) (t : R)
    (h : liftR T * U = t • U) (p : ℤ[X]) :
    liftR (aeval T p) * U = aeval t p • U := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C,algebraMap_int_eq,Int.coe_castRingHom,liftR,map_intCast]
    rw [← map_intCast (Matrix.scalar ι : R →+* Matrix ι ι R) a]
    ext i j
    rw [scalar_apply,diagonal_mul,Matrix.smul_apply,smul_eq_mul]
  | add p q hp hq => simp only [map_add,Matrix.add_mul,hp,hq,add_smul]
  | monomial n a ih =>
    rw [pow_succ',← mul_assoc,mul_comm (C a) X,mul_assoc]
    generalize C a * X ^ n = q at *
    simp only [map_mul,aeval_X,Matrix.mul_assoc,ih,Matrix.mul_smul,h,smul_smul]
    rw [mul_comm]

variable {k : ℕ}
abbrev Idx (k : ℕ) := Fin (k+1)
abbrev U (θ : Idx k → ℝ) := vandermonde θ
abbrev last (k : ℕ) := Fin.last k
def weights (θ : Idx k → ℝ) := (U θ)⁻¹ (last k)
def W (T : Z (Idx k)) : Z (Idx k) := of fun i j => (T^i.val) (last k) j

structure Model (θ : Idx k → ℝ) (T : Z (Idx k)) : Prop where
  inj : Function.Injective θ
  root : U θ * liftR T = diagonal θ * U θ

variable {θ : Idx k → ℝ} {T : Z (Idx k)}

theorem invert (h : Model θ T) : IsUnit (U θ).det :=
  isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr h.inj)

theorem eigen (h : Model θ T) (n : ℕ) :
    U θ * cast.mapMatrix (T^n) = diagonal (fun i => θ i ^ n) * U θ := by
  simpa using eval_left T _ _ h.root (X^n)

theorem row (h : Model θ T) (n : ℕ) (j : Idx k) :
    (↑((T^n) (last k) j) : ℝ) = ∑ i, weights θ i * θ i ^ n * θ i ^ j.val := by
  have e := congrArg (fun A => (U θ)⁻¹ * A) (eigen h n)
  dsimp only at e
  rw [← Matrix.mul_assoc,nonsing_inv_mul _ (invert h),Matrix.one_mul,← Matrix.mul_assoc] at e
  change cast.mapMatrix (T^n) (last k) j = _
  rw [e,mul_apply];simp only [mul_diagonal,U,vandermonde_apply,weights]

theorem gram (h : Model θ T) :
    cast.mapMatrix (W T) = (U θ)ᵀ * diagonal (weights θ) * U θ := by
  ext i j
  change (↑((T^i.val) (last k) j) : ℝ) = _
  rw [row h,mul_apply]
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_diagonal,transpose_apply,mul_comm _ (weights θ l)];rfl

theorem initial (h : Model θ T) (n : ℕ) (j : Idx k) (b : n+j.val ≤ k) :
    (T^n) (last k) j = if n+j.val = k then 1 else 0 := by
  let a : Idx k := ⟨n+j.val,by omega⟩
  have e := row h 0 a
  simp only [pow_zero,Matrix.one_apply,Int.cast_ite,Int.cast_one,Int.cast_zero,mul_one] at e
  have g : last k = a ↔ n+j.val = k := by simp [Fin.ext_iff,last,a,eq_comm]
  simp only [g] at e
  apply Int.cast_injective (α := ℝ)
  rw [row h,Int.cast_ite,Int.cast_one,Int.cast_zero,e]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc,← pow_add]

theorem anti {n : ℕ} (H : Z (Fin n)) (v : ℤ)
    (e : ∀ i j : Fin n, i.val+j.val < n →
       H i j = if i.val+j.val+1=n then v else 0) :
    Associated H.det (v^n) := by
  let M := H.submatrix Fin.revPerm id
  have t : M.BlockTriangular id := by
    intro i j ij
    change H i.rev j = 0
    change j < i at ij
    rw [e,if_neg] <;> simp only [Fin.val_rev] <;> omega
  have d : M.det = v^n := by
    rw [det_of_upperTriangular t]
    have g (i : Fin n) : M i i = v := by
      change H i.rev i = v
      rw [e,if_pos] <;> simp only [Fin.val_rev] <;> omega
    simp [g]
  rw [← d]
  exact ⟨Equiv.Perm.sign Fin.revPerm,by rw [mul_comm];exact (det_permute _ _).symm⟩

theorem unitW (h : Model θ T) : IsUnit (W T).det := by
  have e := anti (W T) 1 (by
    intro i j ij
    unfold W
    rw [of_apply,initial h _ _ (by omega)]
    simp)
  rw [one_pow] at e
  obtain ⟨u,hu⟩ := e
  exact isUnit_iff_exists_inv.mpr ⟨u,hu⟩

def A (T : Z ι) (b v : ℤ) := b • (1 : Z ι) + v • T
def H (T : Z (Idx k)) (b v : ℤ) := W T * A T b v
def z (k : ℕ) : Idx k → ℤ := Pi.single (last k) (1:ℤ)

theorem qvalue (h : Model θ T) (b v : ℤ) :
    Associated (Q (H T b v) (z k)) (v^k) := by
  simp only [Q,z,single_dotProduct,one_mul,mulVec_single_one,col_apply,
    adjugate_fin_succ_eq_det_submatrix,last,Fin.succAbove_last]
  rw [← two_mul, pow_mul,show (-1:ℤ)^2=1 by decide,one_pow,one_mul]
  apply anti
  intro i j ij
  simp only [submatrix_apply,H,A,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_one,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have e : W T i.castSucc j.castSucc = 0 := by
    change (T^i.val) (last k) j.castSucc = 0
    rw [initial h,if_neg] <;> simp <;> omega
  have f : (W T * T) i.castSucc j.castSucc = (T^(i.val+1)) (last k) j.castSucc := by
    rw [pow_succ];rfl
  rw [e,f,initial h _ _ (by simp;omega)]
  simp only [Fin.coe_castSucc]
  split_ifs <;> omega

theorem action (h : Model θ T) (b v : ℤ) :
    U θ * cast.mapMatrix (A T b v) = diagonal (fun i => (b:ℝ)+v*θ i) * U θ := by
  have e : cast.mapMatrix (A T b v) = (b:ℝ) • (1 : Matrix _ _ ℝ) + (v:ℝ) • cast.mapMatrix T := by
    ext i j
    change (↑(A T b v i j):ℝ) = _
    simp only [A,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul]
    simp [Matrix.one_apply]
  rw [e,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_one,h.root]
  ext i j
  simp [diagonal_mul,add_mul,mul_assoc]

theorem detEigen (h : Model θ T) {M : Z (Idx k)} {f : Idx k → ℝ}
    (e : U θ * cast.mapMatrix M = diagonal f * U θ) :
    (M.det:ℝ) = ∏ i, f i := by
  have d := congrArg Matrix.det e
  rw [det_mul,det_mul,← RingHom.map_det,det_diagonal,mul_comm _ (U θ).det] at d
  exact mul_left_cancel₀ (invert h).ne_zero d

end FirstPrimes.PowerBasis
