import LatticeReal
import LatticePair

/-! Norm of a coprime factor of a square, with arbitrary real signs.
The Gram determinant comparison follows LatticeReal.compare.
Ian Doxsee used Astra 6.3 extensively. -/
namespace LatticeReal
open Matrix Module FirstPrimes.Inertia Finset
variable {R : Type} [CommRing R] {p : PowerBasis ℤ R}

private theorem product_square (E : Places p) (L : R →ₗ[ℤ] ℤ) {a : R} (pos : ∀ i, E.σ i a ≠ 0)
    (c b : Fin p.dim → R) (q : Fin p.dim → Fin p.dim → R)
    (prod : ∀ i j, a * q i j = b i * b j)
    (B H : Mat p.dim) (hb : ∀ i j, B i j = L (c i * c j))
    (hh : ∀ i j, H i j = L (q i j)) (ub : IsUnit B.det) (uh : IsUnit H.det) :
    ∀ t : Fin p.dim → ℤ, (∀ i, b i = t i • c i) →
      ∃ z : ℤ, (∏ i, E.σ i a) = (z:ℝ)^2 ∨ (∏ i, E.σ i a) = -(z:ℝ)^2 := by
  obtain ⟨w,h⟩ := weights E L
  let X := Matrix.of (fun i j => E.σ i (c j))
  let Y := Matrix.of (fun i j => E.σ i (b j))
  let w' := fun i => w i / E.σ i a
  have bx : cast.mapMatrix B = Xᵀ * diagonal w * X := by
    ext i j
    change (B i j : ℝ) = _
    rw [hb,h,mul_apply]
    apply sum_congr rfl
    intro k _
    rw [mul_diagonal,transpose_apply,map_mul, mul_comm _ (w k), mul_assoc]
    rfl
  have hy : cast.mapMatrix H = Yᵀ * diagonal w' * Y := by
    ext i j
    change (H i j : ℝ) = _
    rw [hh,h,mul_apply]
    apply sum_congr rfl
    intro k _
    rw [mul_diagonal,transpose_apply]
    have eq := congrArg (E.σ k) (prod i j)
    rw [map_mul,map_mul] at eq
    change _ = E.σ k (b i) * (w k / E.σ k a) * E.σ k (b j)
    have ne := pos k
    field_simp
    linear_combination w k * eq
  intro t inc
  have y : Y = X * diagonal (fun i => (t i:ℝ)) := by
    ext i j
    rw [mul_diagonal]
    change E.σ i (b j) = E.σ i (c j) * (t j:ℝ)
    rw [inc,zsmul_eq_mul,map_mul,map_intCast,mul_comm]
  have eq : (H.det:ℝ) * (∏ i, E.σ i a) = B.det * ((∏ i, t i : ℤ) : ℝ)^2 := by
    change cast H.det * _ = cast B.det * _
    rw [RingHom.map_det,RingHom.map_det,bx,hy,y]
    simp only [det_mul,det_transpose,det_diagonal,w',prod_div_distrib,Int.cast_prod]
    have ne : (∏ i, E.σ i a) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => pos i)
    field_simp
  refine ⟨∏ i, t i,?_⟩
  rcases Int.isUnit_iff.mp ub with e|e <;> rcases Int.isUnit_iff.mp uh with f|f <;>
    rw [e,f] at eq <;> norm_num only [Int.cast_one,Int.cast_neg,neg_mul,one_mul] at eq
  · exact Or.inl eq
  · exact Or.inr (neg_eq_iff_eq_neg.mp eq)
  · exact Or.inr eq
  · exact Or.inl (neg_inj.mp eq)

open LatticeIdeal

theorem norm_square [IsDomain R] (E : Places p) {a d y m : R}
    (ha : a ≠ 0) (sq : a*d=y^2) (co : IsCoprime a d)
    (hm : a = 1+2*m) (nz : ∀ i, E.σ i a ≠ 0) :
    ∃ z : ℤ, (∏ i, E.σ i a) = (z:ℝ)^2 ∨ (∏ i, E.σ i a) = -(z:ℝ)^2 := by
  obtain ⟨c,b,t,inc,_⟩ := bases p.basis ha y hm
  have ub := gram_B_unit (top p) (perfect_top p) c
  have uh := gram_H_unit (top p) (perfect_top p) ha sq co b
  exact product_square E (top p) nz c (fun j => (b j:R))
    (fun i j => divprod sq (b i) (b j)) (fun i j => divprod_spec sq (b i) (b j))
    (gram (B (top p)) c) (gram (H (top p) ha sq) b) (fun _ _ => rfl) (fun _ _ => rfl)
    ub uh t inc

#print axioms norm_square
end LatticeReal
