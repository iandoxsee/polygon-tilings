/- Ian Doxsee used Astra 6.3 extensively. ChatGPT and Codex assisted with the proof and formalization. -/
import LatticeCompare
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Data.Matrix.Basis

/-! Integral basis choices for the rank-one comparison. -/
namespace LatticeCompare
open Matrix FirstPrimes.Shear FirstPrimes.Inertia FirstPrimes.IntegralQR
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev two := Int.castRingHom (ZMod 2)

/-- Every mod-two basis lifts to an integral basis. -/
theorem lift_two (M : Matrix ι ι (ZMod 2)) (hd : M.det ≠ 0) :
    ∃ T : Matrix ι ι ℤ, IsUnit T.det ∧ two.mapMatrix T = M := by
  apply diagonal_transvection_induction_of_det_ne_zero _ M hd
  · intro D h
    have e : D = fun _ => 1 := by
      ext i
      rw [det_diagonal,Finset.prod_ne_zero_iff] at h
      exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ (h i (Finset.mem_univ _))
    exact ⟨1,by simp,by simp [e]⟩
  · intro t
    refine ⟨transvection t.i t.j (t.c.val:ℤ),by rw [det_transvection_of_ne t.i t.j t.hij];simp,?_⟩
    unfold TransvectionStruct.toMatrix transvection
    rw [map_add,map_one,RingHom.mapMatrix_apply,map_single]
    simp [two]
  · rintro A B _ _ ⟨U,hU,rfl⟩ ⟨V,hV,rfl⟩
    exact ⟨U*V,by rw [det_mul];exact hU.mul hV,map_mul _ _ _⟩

theorem sum_mul (X Y : Matrix ι ι (ZMod 4)) :
    (1+(2:ZMod 4) • X) * (1+(2:ZMod 4) • Y) = 1+(2:ZMod 4) • (X+Y) := by
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,show (2:ZMod 4)*2 = 0 by decide,zero_smul,add_zero,smul_add]
  ac_rfl

/-- Lift a prescribed first-order correction at 2. Diagonal toggles are
sign changes. Off-diagonal toggles are elementary shears. -/
theorem lift_correction (X : Matrix ι ι (ZMod 4)) :
    ∃ T : Matrix ι ι ℤ, IsUnit T.det ∧ four.mapMatrix T = 1+(2:ZMod 4) • X := by
  induction X using Matrix.induction_on' with
  | h_zero => exact ⟨1,by simp,by simp⟩
  | h_add X Y hx hy =>
    obtain ⟨U,hu,eu⟩ := hx
    obtain ⟨V,hv,ev⟩ := hy
    exact ⟨U*V,by rw [det_mul];exact hu.mul hv,by rw [map_mul,eu,ev,sum_mul]⟩
  | h_std_basis i j x =>
    have small : ∀ a : ZMod 4, 2*a = 0 ∨ 2*a = -2 := by decide
    rw [smul_single,smul_eq_mul]
    rcases small x with h|h
    · exact ⟨1,by simp,by simp [h]⟩
    refine ⟨1+single i j (-2),?_,?_⟩
    · by_cases e : i=j
      · subst j
        apply (isUnit_iff_isUnit_det _).mp
        refine ⟨⟨_,1+single i i (-2),?_,?_⟩,rfl⟩ <;>
          rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
            single_mul_single_same, add_assoc, ← single_add, ← single_add] <;> norm_num
      · change IsUnit (transvection i j (-2:ℤ)).det
        rw [det_transvection_of_ne i j e];simp
    · rw [map_add,map_one,RingHom.mapMatrix_apply,map_single,h]
      simp

theorem corrected (H X : Matrix ι ι (ZMod 4)) (hs : Hᵀ=H) :
    (1+(2:ZMod 4) • X)ᵀ * H * (1+(2:ZMod 4) • X) =
    H + (2:ZMod 4) • ((H*X) + (H*X)ᵀ) := by
  rw [transpose_add,transpose_one,transpose_smul,Matrix.add_mul,
    Matrix.one_mul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_one,
    Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,smul_add,smul_smul,
    show (2:ZMod 4)*2 = 0 by decide,zero_smul,add_zero,transpose_mul,hs,smul_add]
  rw [add_right_comm,add_assoc]

theorem align (C D : Matrix ι ι ℤ)
    (hc : Cᵀ=C) (hd : Dᵀ=D) (uc : IsUnit C.det)
    (pair : ∀ i j, D i j ≡ C i j [ZMOD 2])
    (diag : ∀ i, D i i ≡ C i i [ZMOD 4]) :
    ∃ T : Matrix ι ι ℤ, IsUnit T.det ∧ Same D (Tᵀ*C*T) := by
  let f := Fintype.equivFin ι
  let U := (of fun i j : ι => if f i < f j then four ((D i j - C i j)/2) else 0)
  let H := four.mapMatrix C
  have hH : Hᵀ=H := by unfold H;rw [RingHom.mapMatrix_apply,← transpose_map,hc]
  have unit : IsUnit H.det := by
    unfold H
    rw [← RingHom.map_det]
    exact uc.map _
  have eq : four.mapMatrix D = H + (2:ZMod 4) • (U+Uᵀ) := by
    have off (i j : ι) : four (D i j) = four (C i j) +
        2 * four ((D i j - C i j)/2) := by
      have e := pair i j
      unfold Int.ModEq at e
      rw [← map_ofNat four 2,← map_mul,← map_add,show C i j + 2 * ((D i j - C i j)/2) =
        D i j by omega]
    ext i j
    change four (D i j) = four (C i j) + 2 * (U i j + U j i)
    rcases lt_trichotomy (f i) (f j) with h|h|h
    · simpa [U,h,not_lt.mpr h.le] using off i j
    · have e := f.injective h
      subst j
      simpa [U,four] using (ZMod.intCast_eq_intCast_iff _ _ 4).mpr (diag i)
    · have d : D j i = D i j := congrFun (congrFun hd i) j
      have c : C j i = C i j := congrFun (congrFun hc i) j
      simpa [U,h,not_lt.mpr h.le,d,c] using off j i
  obtain ⟨T,ht,et⟩ := lift_correction (H⁻¹ * U)
  refine ⟨T,ht,?_⟩
  have t : four.mapMatrix Tᵀ = (four.mapMatrix T)ᵀ := transpose_map
  unfold Same
  rw [eq,map_mul,map_mul,t,et,corrected H _ hH,Matrix.mul_nonsing_inv_cancel_left H U unit]

theorem congr_cert (C T : Matrix ι ι ℤ) {n : ℕ} (cert : Cert C n) :
    Cert (Tᵀ*C*T) n := by
  apply transport cert (FirstPrimes.Inertia.cast.mapMatrix T)
  rw [map_mul,map_mul]
  rfl

theorem congr_det (C T : Matrix ι ι ℤ) (unit : IsUnit T.det) :
    (Tᵀ*C*T).det=C.det := by
  rw [det_mul,det_mul,det_transpose]
  rcases Int.isUnit_iff.mp unit with h|h <;> rw [h] <;> ring

/-- The congruences are needed only on diagonal norms modulo four and
bilinear entries modulo two. -/
theorem nonneg (B C : Matrix ι ι ℤ) (y : ι → ℤ) {n : ℕ}
    (b : Bᵀ=B) (c : Cᵀ=C) (d : IsUnit B.det) (e : C.det=B.det)
    (cb : Cert B n) (cc : Cert C n)
    (hy : 0 ≤ (B *ᵥ y) ⬝ᵥ y)
    (pair : ∀ i j, B i j ≡ C i j [ZMOD 2])
    (diag : ∀ i, B i i + 2 * (B *ᵥ y) i ≡ C i i [ZMOD 4]) :
    ((B *ᵥ y) ⬝ᵥ y) % 4 = 0 := by
  let D := bump B (B *ᵥ y)
  have hd : Dᵀ=D := by unfold D;rw [bump,transpose_add,b,transpose_smul,transpose_vecMulVec]
  have p (i j : ι) : D i j ≡ C i j [ZMOD 2] := by
    have h := pair i j
    change B i j + 2 * ((B *ᵥ y) i * (B *ᵥ y) j) ≡ C i j [ZMOD 2]
    unfold Int.ModEq at *
    omega
  have q (i : ι) : D i i ≡ C i i [ZMOD 4] := by
    apply Int.ModEq.trans _ (diag i)
    change B i i + 2 * ((B *ᵥ y) i * (B *ᵥ y) i) ≡ _ [ZMOD 4]
    generalize (B *ᵥ y) i = z
    have ev : z*z ≡ z [ZMOD 2] := by
      unfold Int.ModEq
      rw [Int.mul_emod]; rcases (show z%2=0 ∨ z%2=1 by omega) with h|h <;> rw [h] <;> decide
    unfold Int.ModEq at *
    omega
  obtain ⟨T,u,h⟩ := align C D c hd (by rwa [e]) p q
  apply aligned B (Tᵀ*C*T) y b _ d ((congr_det C T u).trans e) cb (congr_cert C T cc) hy h
  rw [transpose_mul,transpose_mul,c,transpose_transpose,Matrix.mul_assoc]

/-- Append the same positive line on both sides. An even last coordinate
increases the norm without changing the functional or the norm modulo four. -/
theorem compare (B C : Matrix ι ι ℤ) (y : ι → ℤ) {n : ℕ}
    (b : Bᵀ=B) (c : Cᵀ=C) (d : IsUnit B.det) (e : C.det=B.det)
    (cb : Cert B n) (cc : Cert C n)
    (pair : ∀ i j, B i j ≡ C i j [ZMOD 2])
    (diag : ∀ i, B i i + 2 * (B *ᵥ y) i ≡ C i i [ZMOD 4]) :
    ((B *ᵥ y) ⬝ᵥ y) % 4 = 0 := by
  let s := (B *ᵥ y) ⬝ᵥ y
  let y' : big ι → ℤ := Sum.elim (fun _ => 2*s) y
  have vec : aug B *ᵥ y' = Sum.elim (fun _ => 2*s) (B *ᵥ y) := by
    ext (i|i)
    · simp [aug,y',mulVec,dotProduct,Fintype.sum_sum_type]
    · simp [aug,y',mulVec,dotProduct,Fintype.sum_sum_type]
  have norm : ((aug B *ᵥ y') ⬝ᵥ y') = 4 * (s*s) + s := by
    rw [vec]
    simp [y',dotProduct,Fintype.sum_sum_type]
    unfold s dotProduct
    ring
  have hy : 0 ≤ (aug B *ᵥ y') ⬝ᵥ y' := by
    rw [norm]
    nlinarith [sq_nonneg (2*s+1)]
  have pair' : ∀ i j, aug B i j ≡ aug C i j [ZMOD 2] := by
    rintro (i|i) (j|j) <;> simp [aug,pair]
  have diag' : ∀ i, aug B i i + 2 * (aug B *ᵥ y') i ≡ aug C i i [ZMOD 4] := by
    rw [vec]
    rintro (i|i)
    · change (1:ℤ) + 2 * (2*s) ≡ 1 [ZMOD 4]
      unfold Int.ModEq;omega
    · exact diag i
  have h := nonneg (aug B) (aug C) y'
    (by simp [aug,fromBlocks_transpose,b]) (by simp [aug,fromBlocks_transpose,c])
    (by rwa [detAug]) (by rwa [detAug,detAug]) (augCert cb) (augCert cc) hy pair' diag'
  rw [norm] at h
  change s % 4 = 0
  omega

#print axioms compare
end LatticeCompare
