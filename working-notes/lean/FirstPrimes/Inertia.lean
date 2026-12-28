import FirstPrimes.Shear
import Mathlib.Data.Real.Basic

noncomputable section
namespace FirstPrimes.Inertia
open Matrix FirstPrimes.Shear
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

abbrev cast := Int.castRingHom ℝ
def count (c : ι → ℝ) : ℕ := ∑ i, if c i < 0 then 1 else 0

def Cert (H : Matrix ι ι ℤ) (n : ℕ) :=
  ∃ (c : ι → ℝ) (X : Matrix ι ι ℝ), count c = n ∧
    cast.mapMatrix H = Xᵀ * diagonal c * X

omit [DecidableEq ι] in
theorem count_eq (c : ι → ℝ) : count c = Fintype.card {i // c i < 0} := by
  simp [count,Fintype.card_subtype]

theorem restrict_le (c : κ → ℝ) (d : ι → ℝ) (A : Matrix ι κ ℝ)
    (hc : ∀ k, c k < 0) (he : diagonal c = Aᵀ * diagonal d * A) :
    Fintype.card κ ≤ count d := by
  let B := A.submatrix (fun i : {i // d i < 0} => i.val) id
  have inj : Function.Injective B.mulVecLin := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro v hv
    by_contra vn
    obtain ⟨k,hk⟩ := Function.ne_iff.mp vn
    have hn : v ⬝ᵥ diagonal c *ᵥ v < 0 := by
      simp only [dotProduct,mulVec_diagonal,← mul_assoc, mul_comm _ (c _)]
      apply Finset.sum_neg'
      · intro j _
        rw [mul_assoc,← sq]
        exact mul_nonpos_of_nonpos_of_nonneg (hc j).le (sq_nonneg _)
      · refine ⟨k,Finset.mem_univ _,?_⟩
        rw [mul_assoc,← sq]
        exact mul_neg_of_neg_of_pos (hc k) (sq_pos_of_ne_zero hk)
    rw [he,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
      transpose_transpose] at hn
    apply (not_le.mpr hn)
    unfold dotProduct
    apply Finset.sum_nonneg
    intro j _
    rw [mulVec_diagonal]
    by_cases hj : d j < 0
    · have hz : (A *ᵥ v) j = 0 := congrFun hv ⟨j,hj⟩
      rw [hz,zero_mul]
    · rw [mul_left_comm,← sq]
      exact mul_nonneg (le_of_not_gt hj) (sq_nonneg _)
  simpa only [count_eq,Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective inj

theorem compare (c d : ι → ℝ) (T : Matrix ι ι ℝ)
    (he : diagonal c = Tᵀ * diagonal d * T) : count c ≤ count d := by
  let f := fun i : {i // c i < 0} => i.val
  rw [count_eq c]
  apply restrict_le (c ∘ f) d (T.submatrix id f) (fun k => k.property)
  have h : diagonal (c ∘ f) = (diagonal c).submatrix f f := by
    ext i j
    simp [diagonal_apply,f,← Subtype.ext_iff]
  rw [h,he]
  ext i j
  simp [mul_apply,diagonal_apply]

theorem le {H : Matrix ι ι ℤ} (hd : H.det ≠ 0) {n m : ℕ}
    (h : Cert H n) (k : Cert H m) : n ≤ m := by
  obtain ⟨c,X,rfl,h⟩ := h
  obtain ⟨d,Y,rfl,k⟩ := k
  have u : IsUnit X.det := by
    have e := congrArg Matrix.det h
    rw [← RingHom.map_det,det_mul,det_mul,det_transpose] at e
    apply isUnit_iff_ne_zero.mpr
    intro z
    rw [z,mul_zero] at e
    exact hd (Int.cast_eq_zero.mp e)
  apply compare c d (Y * X⁻¹)
  rw [transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc Yᵀ,
    ← Matrix.mul_assoc _ _ X⁻¹,← k,h,Matrix.mul_assoc _ X,
    mul_nonsing_inv X u,Matrix.mul_one,← Matrix.mul_assoc,← transpose_mul,
    mul_nonsing_inv X u,transpose_one,Matrix.one_mul]

theorem unique {H : Matrix ι ι ℤ} (hd : H.det ≠ 0) {n m : ℕ}
    (h : Cert H n) (k : Cert H m) : n = m := le_antisymm (le hd h k) (le hd k h)

theorem transport {H K : Matrix ι ι ℤ} {n : ℕ} (h : Cert K n)
    (T : Matrix ι ι ℝ) (e : cast.mapMatrix H = Tᵀ * cast.mapMatrix K * T) : Cert H n := by
  obtain ⟨c,X,cn,h⟩ := h
  exact ⟨c,X*T,cn,by rw [e,h,transpose_mul];simp only [Matrix.mul_assoc]⟩

theorem reindex {H : Matrix ι ι ℤ} {n : ℕ} (e : κ ≃ ι) (h : Cert H n) :
    Cert (H.submatrix e e) n := by
  obtain ⟨c,X,cn,h⟩ := h
  refine ⟨c ∘ e,X.submatrix e e,(e.sum_comp (fun i => if c i < 0 then 1 else 0)).trans cn,?_⟩
  have h' : diagonal (c ∘ e) = (diagonal c).submatrix e e := by
    ext i j
    simp [diagonal_apply]
  change (cast.mapMatrix H).submatrix e e =
    Xᵀ.submatrix e e * diagonal (c ∘ e) * X.submatrix e e
  rw [h,h',submatrix_mul_equiv,submatrix_mul_equiv]

theorem unshift {H : Matrix ι ι ℤ} {n : ℕ} (e : big κ ≃ ι) (x : ι → ℤ)
    (h : Cert (shift H e x) n) : Cert H n := by
  let T := S (x ∘ e)
  have u : S (-(x ∘ e)) * T = 1 := by
    unfold T
    rw [← invS (x ∘ e),mul_adjugate,detS,one_smul]
  have v : H.submatrix e e = Tᵀ * shift H e x * T := by
    unfold shift
    rw [Matrix.mul_assoc _ _ T,Matrix.mul_assoc _ _ T,u,Matrix.mul_one,
      ← Matrix.mul_assoc,← transpose_mul,u,transpose_one,Matrix.one_mul]
  have l := transport (H := H.submatrix e e) h (cast.mapMatrix T)
    (by rw [v,map_mul,map_mul];rfl)
  simpa [Matrix.submatrix_submatrix] using reindex e.symm l

theorem extra {H : Mat κ} {n : ℕ} (h : Cert H.toBlocks₂₂ n)
    (A : Matrix Unit Unit ℝ) (T : Matrix (big κ) (big κ) ℝ)
    (e : cast.mapMatrix H = Tᵀ * fromBlocks A 0 0 (cast.mapMatrix H.toBlocks₂₂) * T) :
    Cert H (n + if A.det < 0 then 1 else 0) := by
  obtain ⟨c,X,cn,h⟩ := h
  let d : big κ → ℝ := Sum.elim (fun _ => A.det) c
  let Y := fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 X
  have g : diagonal d = fromBlocks A 0 0 (diagonal c) := by
    ext (i|i) (j|j) <;> simp [diagonal_apply,d,det_unique]
  refine ⟨d,Y*T,?_,?_⟩
  · rw [count,Fintype.sum_sum_type,← cn,add_comm]
    simp [d,count]
  · have ee : Yᵀ * diagonal d * Y = fromBlocks A 0 0 (cast.mapMatrix H.toBlocks₂₂) := by
      rw [g,h]
      simp [Y,fromBlocks_transpose,fromBlocks_multiply]
    rw [e,← ee,transpose_mul]
    simp only [Matrix.mul_assoc]

theorem up (H : Mat κ) (hs : Hᵀ = H) (hb : H.toBlocks₂₂.det ≠ 0) {n : ℕ}
    (h : Cert H.toBlocks₂₂ n) :
    Cert H (n + if H.det * H.toBlocks₂₂.det < 0 then 1 else 0) := by
  let R := cast.mapMatrix H
  let A := R.toBlocks₁₁
  let B := R.toBlocks₁₂
  let C := R.toBlocks₂₁
  let D := R.toBlocks₂₂
  have sy : Rᵀ = R := congrArg (fun L : Mat κ => cast.mapMatrix L) hs
  have sd : Dᵀ = D := congrArg Matrix.toBlocks₂₂ sy
  have sc : Cᵀ = B := congrArg Matrix.toBlocks₁₂ sy
  have ed : D.det = (H.toBlocks₂₂.det : ℝ) := (cast.map_det H.toBlocks₂₂).symm
  have er : (fromBlocks A B C D).det = (H.det : ℝ) := by
    rw [show fromBlocks A B C D = R from fromBlocks_toBlocks R]
    exact (cast.map_det H).symm
  have dn : D.det ≠ 0 := by rw [ed];exact Int.cast_ne_zero.mpr hb
  letI := invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr dn)
  have en : H.det * H.toBlocks₂₂.det < 0 ↔ (A - B * ⅟D * C).det < 0 := by
    rw [det_fromBlocks₂₂] at er
    have m : H.det * H.toBlocks₂₂.det < 0 ↔ (H.det:ℝ) * H.toBlocks₂₂.det < 0 := by norm_cast
    rw [m,← er,← ed,mul_comm D.det,mul_assoc,← sq]
    simpa only [zero_mul] using (mul_lt_mul_iff_left₀ (sq_pos_of_ne_zero dn) (b := (A - B * ⅟D * C).det) (c := 0))
  rw [if_congr en rfl rfl]
  apply extra h (A - B * ⅟D * C) (fromBlocks 1 0 (⅟D * C) 1)
  have hi : (⅟D)ᵀ = ⅟D := by rw [invOf_eq_nonsing_inv,transpose_nonsing_inv,sd]
  rw [fromBlocks_transpose,transpose_mul,hi,sc,transpose_zero,transpose_one,transpose_one]
  exact (fromBlocks_toBlocks R).symm.trans (fromBlocks_eq_of_invertible₂₂ A B C D)

end FirstPrimes.Inertia
