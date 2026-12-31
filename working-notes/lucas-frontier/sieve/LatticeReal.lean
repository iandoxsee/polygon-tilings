import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import FirstPrimes.PowerBasis

/-! Diagonalization for any split real power basis. This compares a
trace lattice with a divided lattice without class group assumptions.
Ian Doxsee used Astra 6.3 extensively. -/
noncomputable section
namespace LatticeReal
open Matrix Module FirstPrimes.Inertia Finset
variable {R : Type} [CommRing R]

/-- Real embeddings separate the powers of the generator. -/
structure Places (p : PowerBasis ℤ R) where
  σ : Fin p.dim → R →+* ℝ
  inj : Function.Injective fun i => σ i p.gen

variable {p : PowerBasis ℤ R}

/-- Any integral linear functional is a real linear combination of the
embeddings. The same weights work on both sides of the comparison. -/
theorem weights (E : Places p) (L : R →ₗ[ℤ] ℤ) :
    ∃ w : Fin p.dim → ℝ, ∀ x : R, (L x : ℝ) = ∑ i, w i * E.σ i x := by
  let M := vandermonde (fun i => E.σ i p.gen)
  have u : IsUnit M.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr E.inj)
  let v := fun j => (L (p.basis j) : ℝ)
  let w := Mᵀ⁻¹ *ᵥ v
  have e : Mᵀ *ᵥ w = v := by
    have t : IsUnit Mᵀ.det := by rw [det_transpose]; exact u
    unfold w
    rw [mulVec_mulVec, mul_nonsing_inv _ t, one_mulVec]
  have h (j) : (L (p.basis j) : ℝ) = ∑ i, w i * E.σ i (p.basis j) := by
    have q := congrFun e j
    simp only [mulVec,dotProduct,transpose_apply,M,vandermonde_apply,v] at q
    rw [← q]
    apply sum_congr rfl
    intro i _
    rw [p.basis_eq_pow,map_pow,mul_comm]
  refine ⟨w,fun x => ?_⟩
  conv_lhs => rw [← p.basis.sum_repr x, map_sum, Int.cast_sum]
  conv_rhs => enter [2,i,2]; rw [← p.basis.sum_repr x,map_sum]
  simp only [map_smul L]
  simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_id, h, map_mul, map_intCast, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

variable {d : ℕ}
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

theorem compare (E : Places p) (L : R →ₗ[ℤ] ℤ) {a : R} (pos : ∀ i, 0 < E.σ i a)
    (c b : Fin p.dim → R) (q : Fin p.dim → Fin p.dim → R)
    (prod : ∀ i j, a * q i j = b i * b j)
    (B H : Mat p.dim) (hb : ∀ i j, B i j = L (c i * c j))
    (hh : ∀ i j, H i j = L (q i j)) (ub : IsUnit B.det) (uh : IsUnit H.det) :
    H.det = B.det ∧ ∃ n, Cert B n ∧ Cert H n := by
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
    have ne := (pos k).ne'
    field_simp
    linear_combination w k * eq
  have cnt : count w' = count w := by
    unfold count
    apply sum_congr rfl
    intro i _
    have eq : w' i < 0 ↔ w i < 0 := by unfold w'; rw [div_lt_iff₀ (pos i),zero_mul]
    simp only [eq]
  refine ⟨?_,count w,⟨w,X,rfl,bx⟩,⟨w',Y,cnt,hy⟩⟩
  have posdet : 0 ≤ (B.det:ℝ)*H.det := by
    change 0 ≤ cast B.det * cast H.det
    rw [RingHom.map_det, RingHom.map_det,bx,hy]
    simp only [det_mul, det_transpose, det_diagonal, w', prod_div_distrib]
    have t : 0 < ∏ i, E.σ i a := prod_pos fun i _ => pos i
    rw [show X.det * (∏ i, w i) * X.det *
        (Y.det * ((∏ i, w i) / ∏ i, E.σ i a) * Y.det) =
        (X.det * Y.det * ∏ i, w i)^2 / ∏ i, E.σ i a by ring]
    exact div_nonneg (sq_nonneg _) t.le
  rcases Int.isUnit_iff.mp ub with e|e <;> rcases Int.isUnit_iff.mp uh with f|f <;>
    rw [e,f] at posdet ⊢ <;> norm_num at *
end LatticeReal
#print axioms LatticeReal.compare
