import NormalScale
import NormalPascal
import Mathlib.Data.Nat.Choose.Basic

/-! The scaled determinant is integral, with explicit residue modulo q.
No intermediate subsets or Vandermonde bounds enter this calculation. -/
namespace FirstPrimes.Normal
open PowerSeries Finset Matrix
noncomputable section

/-- Entry at row i and column j of the triangular coefficient matrix. -/
def term (f : Series) (i j : ℕ) : ℚ := if j ≤ i then coeff (i-j) f else 0

def block (f : Series) (s k : ℕ) : Matrix (Fin k) (Fin k) ℚ :=
  of fun i j => term f (s+i) j

def integerEntry (f : Series) (q i j : ℕ) : ℤ :=
  i.choose j * (scaled q f (i-j)).num

def integerBlock (f : Series) (q s k : ℕ) : Matrix (Fin k) (Fin k) ℤ :=
  of fun i j => integerEntry f q (s+i) j

theorem D_choose (q i j : ℕ) (hj : j ≤ i) :
    D q j * (i.choose j * D q (i-j)) = D q i := by
  unfold D
  calc
    _ = (q^j * q^(i-j)) * (i.choose j * j.factorial * (i-j).factorial) := by ring
    _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial hj,← pow_add,Nat.add_sub_of_le hj]

variable {F : Integral} {f : Series} {p q : ℕ}
    (hu : coeff 0 F = 1) (h0 : coeff 0 f = 1) (he : f^q=(liftSeries F)^p)
include hu h0 he

theorem scaled_entry (i j : ℕ) :
    (D q j : ℚ) * (integerEntry f q i j:ℚ) = D q i * term f i j := by
  by_cases h : j ≤ i
  · rw [integerEntry,Int.cast_mul,Int.cast_natCast,
      (scaled_residue F f p q hu h0 he _).extract.1,scaled,term,if_pos h,
      ← mul_assoc ((i.choose j):ℚ),← mul_assoc,← Nat.cast_mul,← Nat.cast_mul,D_choose _ _ _ h]
  · simp [integerEntry,term,h,Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

theorem integral_det (s k : ℕ) :
    (∏ j : Fin k, (D q j:ℚ)) * ((integerBlock f q s k).det:ℚ) =
      (∏ i : Fin k, (D q (s+i):ℚ)) * (block f s k).det := by
  let A := integerBlock f q s k
  let B := block f s k
  let φ := Int.castRingHom ℚ
  change (∏ j : Fin k, (D q j:ℚ)) * φ A.det = _ * B.det
  rw [RingHom.map_det,← det_mul_row,← det_mul_column]
  congr 1
  ext i j
  exact scaled_entry hu h0 he (s+i) j

theorem residue_det (s k : ℕ) :
    ((integerBlock f q s k).det : ZMod q) = slope F p q ^ (s*k) := by
  let φ := Int.castRingHom (ZMod q)
  change φ (integerBlock f q s k).det = _
  rw [RingHom.map_det,← det_pascal]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply,Matrix.map_apply]
  change (integerEntry f q (s+i) j : ZMod q) = entry (slope F p q) (s+i) j
  rw [integerEntry,Int.cast_mul,Int.cast_natCast,
    (scaled_residue F f p q hu h0 he _).extract.2]
  rfl

/-- A single integer witnesses the exact identity and congruence.
The assertion includes the empty determinant, with value one. -/
theorem block_congruence (s k : ℕ) :
    ∃ z : ℤ, (∏ i : Fin k, (D q (s+i):ℚ)) * (block f s k).det =
      (∏ i : Fin k, (D q i:ℚ)) * z ∧
      z ≡ ((p:ℤ) * coeff 1 F)^(s*k) [ZMOD (q:ℤ)] := by
  refine ⟨(integerBlock f q s k).det,(integral_det hu h0 he s k).symm,?_⟩
  rw [← ZMod.intCast_eq_intCast_iff,residue_det hu h0 he,Int.cast_pow,
      Int.cast_mul,Int.cast_natCast,slope]

end
end FirstPrimes.Normal
#print axioms FirstPrimes.Normal.integral_det
#print axioms FirstPrimes.Normal.residue_det
#print axioms FirstPrimes.Normal.block_congruence
