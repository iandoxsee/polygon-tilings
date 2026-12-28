import FirstPrimes.SignedQR
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace FirstPrimes.Border
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def Q (H : Matrix ι ι ℤ) (x : ι → ℤ) := x ⬝ᵥ H.adjugate *ᵥ x

theorem block (H : Matrix ι ι ℤ) (A : Matrix κ κ ℤ) (B : Matrix κ ι ℤ) (C : Matrix ι κ ℤ) :
    (fromBlocks A B C H).det * H.det ^ Fintype.card κ =
      (H.det • A - B * H.adjugate * C).det * H.det := by
  have e := det_mul (fromBlocks A B C H)
    (fromBlocks (H.det • (1 : Matrix κ κ ℤ)) 0 (-(H.adjugate * C)) 1)
  rw [fromBlocks_multiply,det_fromBlocks_zero₁₂,det_smul,det_one,det_one,
    mul_one,mul_one,mul_one] at e
  simp only [Matrix.mul_zero,zero_add,Matrix.mul_one, Matrix.mul_smul, Matrix.mul_neg,
    ← Matrix.mul_assoc,H.mul_adjugate,Matrix.smul_mul,Matrix.one_mul,
    add_neg_cancel,← sub_eq_add_neg,det_fromBlocks_zero₂₁] at e
  exact e.symm

omit [Fintype κ] [DecidableEq κ] in
theorem entry (H : Matrix ι ι ℤ) (B : Matrix κ ι ℤ) (i j : κ) :
    (B * H.adjugate * Bᵀ) i j = B i ⬝ᵥ H.adjugate *ᵥ B j := by
  rw [dotProduct_mulVec];rfl

theorem single (H : Matrix ι ι ℤ) (hd : H.det ≠ 0) (a : ℤ) (w : ι → ℤ) :
    (fromBlocks (of fun _ _ : Unit => a) (replicateRow Unit w)
      (replicateCol Unit w) H).det = H.det*a - Q H w := by
  have e := block H (of fun _ _ : Unit => a) (replicateRow Unit w) (replicateRow Unit w)ᵀ
  rw [Fintype.card_unit,pow_one,det_unique (n := Unit),sub_apply,smul_apply,smul_eq_mul,entry] at e
  exact mul_right_cancel₀ hd e

theorem pairing (H : Matrix ι ι ℤ) (hs : Hᵀ = H) (hd : H.det ≠ 0) (x y : ι → ℤ) :
    Q H x * Q H y ≡ (x ⬝ᵥ H.adjugate *ᵥ y)^2 [ZMOD H.det] := by
  let B : Matrix (Fin 2) ι ℤ := of ![x,y]
  have e := block H 0 B Bᵀ
  rw [Fintype.card_fin,smul_zero,zero_sub,det_neg,Fintype.card_fin,det_fin_two,
    entry,entry,entry,entry,show (-1:ℤ)^2=1 by decide,one_mul,
    pow_two,← mul_assoc] at e
  have f : y ⬝ᵥ H.adjugate *ᵥ x = x ⬝ᵥ H.adjugate *ᵥ y := by
    rw [dotProduct_mulVec,← mulVec_transpose,adjugate_transpose,hs,dotProduct_comm]
  change _ * _ = (Q H x * Q H y - (x ⬝ᵥ H.adjugate *ᵥ y)*(y ⬝ᵥ H.adjugate *ᵥ x))*H.det at e
  rw [f,← sq] at e
  rw [Int.modEq_iff_dvd,← neg_sub,dvd_neg,← mul_right_cancel₀ hd e,mul_comm]
  exact dvd_mul_right _ _

theorem jac_eq {a b d : ℤ} (e : a ≡ b [ZMOD d]) :
    jacobiSym a d.natAbs = jacobiSym b d.natAbs := by
  apply jacobiSym.mod_left'
  apply Int.modEq_iff_dvd.mpr
  simpa using Int.modEq_iff_dvd.mp e

theorem square {a d : ℤ} (h : IsCoprime a d) : jacobiSym a d.natAbs ^ 2 = 1 := by
  apply jacobiSym.sq_one
  simpa only [Int.gcd,Int.natAbs_natCast] using Int.isCoprime_iff_gcd_eq_one.mp h

theorem independent (H : Matrix ι ι ℤ) (hs : Hᵀ = H) (hd : H.det ≠ 0) (x y : ι → ℤ)
    (hx : IsCoprime (Q H x) H.det) (hy : IsCoprime (Q H y) H.det) :
    jacobiSym (Q H x) H.det.natAbs = jacobiSym (Q H y) H.det.natAbs := by
  have e := jac_eq (pairing H hs hd x y)
  rw [jacobiSym.mul_left,jacobiSym.pow_left] at e
  have ex := square hx
  have ey := square hy
  rcases jacobiSym.trichotomy (x ⬝ᵥ H.adjugate *ᵥ y) H.det.natAbs with t|t|t <;>
    rw [t] at e <;> norm_num at e <;> first | (rcases e with e|e <;> nlinarith) | nlinarith

theorem expand (H : Matrix ι ι ℤ) (hs : Hᵀ = H) (x y : ι → ℤ) (a b : ℤ) :
    Q H (a • x + b • y) = a^2 * Q H x + 2*a*b*(x ⬝ᵥ H.adjugate *ᵥ y) + b^2 * Q H y := by
  have f : y ⬝ᵥ H.adjugate *ᵥ x = x ⬝ᵥ H.adjugate *ᵥ y := by
    rw [dotProduct_mulVec,← mulVec_transpose,adjugate_transpose,hs,dotProduct_comm]
  simp only [Q,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,f]
  ring

theorem lift (H : Matrix ι ι ℤ) (hs : Hᵀ = H) (hd : Odd H.det)
    (x z : ι → ℤ) (hz : IsCoprime (Q H z) H.det) (i : ι) (hi : x i = 1) :
    ∃ y : ι → ℤ, y i = 1 ∧ (∀ j, y j ≡ x j [ZMOD 4]) ∧ IsCoprime (Q H y) H.det := by
  let S := H.det.natAbs.primeFactors.filter (fun p => ¬p ∣ (Q H x).natAbs)
  let u := ∏ p ∈ S, p
  let b := 4*(u:ℤ)
  let a := 1-b*z i
  refine ⟨a • x + b • z,?_,?_,?_⟩
  · simp [a,hi]
  · intro j
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,a,b]
    rw [Int.modEq_iff_dvd]
    exact ⟨u*(z i*x j-z j),by ring⟩
  rw [expand H hs,isCoprime_comm,Int.isCoprime_iff_gcd_eq_one]
  apply Nat.coprime_of_dvd
  intro p hp dp dq
  haveI : Fact p.Prime := ⟨hp⟩
  have dz : ¬ p ∣ (Q H z).natAbs := by
    intro hn
    have gg : Nat.Coprime (Q H z).natAbs H.det.natAbs := Int.isCoprime_iff_gcd_eq_one.mp hz
    exact hp.not_dvd_one (gg.gcd_eq_one ▸ Nat.dvd_gcd hn dp : p ∣ 1)
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr dq)
  push_cast at e
  by_cases dx : p ∣ (Q H x).natAbs
  · have du : ¬ p ∣ u := by
      intro h
      obtain ⟨r,hr,pr⟩ := ((Nat.prime_iff.mp hp).dvd_finset_prod_iff id).mp h
      obtain ⟨hr,hn⟩ := Finset.mem_filter.mp hr
      have er := (Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primeFactors.mp hr).1).mp pr
      exact hn (er ▸ dx)
    have db : (b : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
      simp only [b,Int.natAbs_mul,Int.natAbs_natCast,hp.dvd_mul]
      rintro (d|d)
      · have hh : p ∣ 2 := hp.dvd_of_dvd_pow (n:=2) (by exact d)
        have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hh
        subst p
        have ho := Int.odd_iff.mp hd
        omega
      · exact du d
    have ez : (↑(Q H z) : ZMod p) ≠ 0 := by
      rwa [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
    have ex := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.natCast_dvd.mpr dx)
    have f := (ZMod.intCast_eq_intCast_iff _ _ p).mpr
      ((pairing H hs (by have := Int.odd_iff.mp hd;omega) x z).of_dvd (Int.natCast_dvd.mpr dp))
    rw [Int.cast_mul,ex,zero_mul,Int.cast_pow] at f
    have g := sq_eq_zero_iff.mp f.symm
    simp [ex,g,db,ez] at e
  · have pm : p ∈ S := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,dp,Int.natAbs_ne_zero.mpr (by have := Int.odd_iff.mp hd;omega)⟩,dx⟩
    have du : p ∣ u := Finset.dvd_prod_of_mem id pm
    have db := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mpr
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr du) 4)
    simp [a,db] at e
    exact dx (Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp e))

end FirstPrimes.Border
