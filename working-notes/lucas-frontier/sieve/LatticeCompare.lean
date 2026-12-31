/- Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and formalization. -/
import FirstPrimes.IntegralQR
import Mathlib.Data.Real.Sqrt

/-! A rank-one perturbation converts the dyadic comparison of unimodular
trace lattices to integral matrix reciprocity. -/
namespace LatticeCompare
open Matrix FirstPrimes.Border FirstPrimes.Shear FirstPrimes.Inertia
open FirstPrimes.IntegralQR

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def bump (B : Matrix ι ι ℤ) (z : ι → ℤ) := B + (2:ℤ) • vecMulVec z z

theorem det_bump (B : Matrix ι ι ℤ) (y : ι → ℤ) :
    (bump B (B *ᵥ y)).det = B.det * (1 + 2 * ((B *ᵥ y) ⬝ᵥ y)) := by
  let z := B *ᵥ y
  have h : replicateCol Unit ((2:ℤ) • y) * replicateRow Unit z =
      (2:ℤ) • vecMulVec y z := by
    ext i j
    simp [mul_apply,replicateCol,replicateRow,vecMulVec_apply,mul_assoc]
  have e := det_one_add_replicateCol_mul_replicateRow (ι := Unit) ((2:ℤ) • y) z
  rw [h,dotProduct_smul,smul_eq_mul] at e
  rw [← show B * (1 + (2:ℤ) • vecMulVec y z) = bump B z by
    rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,mul_vecMulVec];rfl,det_mul,e]

theorem q_bump (B : Matrix ι ι ℤ) (y : ι → ℤ) :
    Q (bump B (B *ᵥ y)) (B *ᵥ y) = B.det * ((B *ᵥ y) ⬝ᵥ y) := by
  let z := B *ᵥ y
  let s := z ⬝ᵥ y
  have u : bump B z *ᵥ y = (1+2*s) • z := by
    rw [bump,add_mulVec,smul_mulVec,vecMulVec_mulVec]
    ext i
    simp [s,z,add_mul,mul_assoc]
  have v := congrArg (fun w => (bump B z).adjugate *ᵥ w) u
  dsimp only [z] at v
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_smul,det_bump,
    mul_comm B.det,MulAction.mul_smul] at v
  have nz : 1+2*s ≠ 0 := by omega
  have p := smul_right_injective _ nz v
  unfold Q
  rw [← p,dotProduct_smul,smul_eq_mul]

private theorem bit {s : ℤ} (hs : 0 ≤ s) (ev : s % 2 = 0)
    (hj : jacobiSym s (1+2*s).natAbs = 1) : s % 4 = 0 := by
  let d := (1+2*s).natAbs
  have odd : Odd d := Nat.odd_iff.mpr (by unfold d;omega)
  have j : jacobiSym (2*s) d = jacobiSym (-1) d :=
    jac_eq (d := 1+2*s) (by rw [Int.modEq_iff_dvd];exact ⟨-1,by ring⟩)
  rw [jacobiSym.mul_left, hj, mul_one, jacobiSym.at_two odd, jacobiSym.at_neg_one odd,
    ZMod.χ₄_nat_one_mod_four (by unfold d;omega)] at j
  by_contra hn
  have e : (d:ZMod 8) = 5 := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast,show (5:ZMod 8).val = 5 by decide]
    unfold d;omega
  rw [e] at j
  exact (by decide : ZMod.χ₈ (5:ZMod 8) ≠ 1) j

private theorem factor_real (s : ℝ) (hs : 0 ≤ s) :
    ∃ t : ℝ, t + t + t*t*s = 2 := by
  let a := Real.sqrt (1+2*s)
  have e : a^2=1+2*s := Real.sq_sqrt (by linarith)
  have hn : 1+a ≠ 0 := by have : 0 ≤ a := Real.sqrt_nonneg _;linarith
  refine ⟨2/(1+a),?_⟩
  field_simp
  linarith

private theorem factor (B : Matrix ι ι ℝ) (y : ι → ℝ) (hs : Bᵀ=B)
    (hy : 0 ≤ (B *ᵥ y) ⬝ᵥ y) :
    ∃ X : Matrix ι ι ℝ, B + (2:ℝ) • vecMulVec (B *ᵥ y) (B *ᵥ y) = Xᵀ * B * X := by
  let z := B *ᵥ y
  obtain ⟨t,ht⟩ := factor_real _ hy
  have hy' : y ᵥ* B = z := by rw [← mulVec_transpose,hs]
  refine ⟨1 + t • vecMulVec y z,?_⟩
  rw [transpose_add,transpose_one,transpose_smul,transpose_vecMulVec,
    Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,vecMulVec_mul,hy',
    Matrix.add_mul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,mul_vecMulVec,
    Matrix.mul_add,Matrix.mul_one,Matrix.smul_mul,Matrix.mul_smul,vecMulVec_mul_vecMulVec,
    vecMulVec_smul,smul_smul,smul_smul]
  change B + (2:ℝ) • vecMulVec z z = B + t • vecMulVec z z +
      (t • vecMulVec z z + (t*t*(z ⬝ᵥ y)) • vecMulVec z z)
  rw [← add_assoc,add_assoc B,← add_smul,add_assoc,← add_smul,ht]

theorem cert_bump (B : Matrix ι ι ℤ) (y : ι → ℤ) {n : ℕ} (hs : Bᵀ=B)
    (hy : 0 ≤ (B *ᵥ y) ⬝ᵥ y) (c : Cert B n) : Cert (bump B (B *ᵥ y)) n := by
  let f := FirstPrimes.Inertia.cast
  have h : f ∘ (B *ᵥ y) = f.mapMatrix B *ᵥ (f ∘ y) := funext (f.map_mulVec B y)
  have hn : 0 ≤ f ((B *ᵥ y) ⬝ᵥ y) := Int.cast_nonneg.mpr hy
  rw [f.map_dotProduct,h] at hn
  obtain ⟨X,hX⟩ := factor (f.mapMatrix B) (f ∘ y)
    (by rw [RingHom.mapMatrix_apply,← transpose_map,hs]) hn
  apply transport c X
  rw [← hX,← h,bump,map_add]
  congr 1
  ext i j
  change f ((2:ℤ) * ((B *ᵥ y) i * (B *ᵥ y) j)) = (2:ℝ) * (f ((B *ᵥ y) i) * f ((B *ᵥ y) j))
  simp

/-- Given aligned bases and a nonnegative representative of the dual vector,
the norm of that vector vanishes modulo four. -/
theorem aligned (B C : Matrix ι ι ℤ) (y : ι → ℤ) {n : ℕ}
    (b : Bᵀ=B) (c : Cᵀ=C) (d : IsUnit B.det) (e : C.det=B.det)
    (cb : Cert B n) (cc : Cert C n)
    (hy : 0 ≤ (B *ᵥ y) ⬝ᵥ y)
    (same : Same (bump B (B *ᵥ y)) C) : ((B *ᵥ y) ⬝ᵥ y) % 4 = 0 := by
  let s := (B *ᵥ y) ⬝ᵥ y
  have ev := sameDet same
  rw [det_bump,e] at ev
  unfold Int.ModEq at ev
  have hs : s % 2 = 0 := by
    unfold s
    rcases Int.isUnit_iff.mp d with h|h <;> rw [h] at ev <;> omega
  have dc : Data C 0 := by
    refine ⟨c,?_,?_⟩
    · rw [e,Int.odd_iff]
      rcases Int.isUnit_iff.mp d with h|h <;> rw [h] <;> decide
    · rw [e]
      exact ⟨0,B.det,by rcases Int.isUnit_iff.mp d with h|h <;> rw [h] <;> ring⟩
  have db : Data (bump B (B *ᵥ y)) (B *ᵥ y) := by
    refine ⟨by rw [bump,transpose_add,b,transpose_smul,transpose_vecMulVec],
      sameOdd (show Same C _ from Eq.symm same) dc.odd,?_⟩
    rw [q_bump,det_bump]
    refine ⟨-2*B.det,B.det,?_⟩
    rcases Int.isUnit_iff.mp d with h|h <;> rw [h] <;> ring
  have j := (FirstPrimes.IntegralQR.compare db dc same (cert_bump B y b hy cb) cc).1
  have nn : half n ≠ 0 := by unfold half;split <;> decide
  unfold ch at j
  replace j := mul_right_cancel₀ nn j
  rw [q_bump,det_bump,e,Int.natAbs_mul,
    show B.det.natAbs = 1 by rcases Int.isUnit_iff.mp d with h|h <;> omega,
    one_mul,jacobiSym.one_right] at j
  apply bit hy hs
  rcases Int.isUnit_iff.mp d with h|h
  · rwa [h,one_mul] at j
  · have ho : Odd (1+2*s).natAbs := Nat.odd_iff.mpr (by unfold s at *;omega)
    rwa [h,neg_one_mul,jacobiSym.neg _ ho,ZMod.χ₄_nat_one_mod_four
      (by unfold s at *;omega),one_mul] at j

#print axioms aligned
end LatticeCompare
