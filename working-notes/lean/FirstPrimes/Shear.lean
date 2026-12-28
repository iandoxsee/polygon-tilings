import FirstPrimes.Normal

namespace FirstPrimes.Shear
open Matrix FirstPrimes.Border FirstPrimes.Normal
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

abbrev big (κ : Type) := Unit ⊕ κ
abbrev o : big κ := Sum.inl ()
abbrev r (j : κ) : big κ := Sum.inr j
abbrev Mat (κ : Type) := Matrix (big κ) (big κ) ℤ

def S (x : big κ → ℤ) : Mat κ :=
  fromBlocks 1 (replicateRow Unit (fun j => x (r j))) 0 1

theorem detS (x : big κ → ℤ) : (S x).det = 1 := by
  simp [S]

theorem invS (x : big κ → ℤ) : (S (-x)).adjugate = S x := by
  have e : S (-x) * S x = 1 := by
    unfold S
    rw [fromBlocks_multiply]
    simp only [Matrix.mul_one,Matrix.one_mul,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero]
    have en : replicateRow Unit (fun j => (-x) (r j)) =
        -replicateRow Unit (fun j => x (r j)) := rfl
    rw [en,add_neg_cancel,fromBlocks_one]
  calc
    _ = (S (-x)).adjugate * (S (-x) * S x) := by rw [e,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,adjugate_mul,detS,one_smul,Matrix.one_mul]

theorem cofactor (H : Mat κ) : H.adjugate o o = H.toBlocks₂₂.det := by
  rw [adjugate_apply]
  have he : H.updateRow o (Pi.single o 1) =
      fromBlocks (1 : Matrix Unit Unit ℤ) 0 H.toBlocks₂₁ H.toBlocks₂₂ := by
    ext (a|a) (b|b) <;> simp [updateRow_apply,o,toBlocks₂₁,toBlocks₂₂]
  rw [he,det_fromBlocks_zero₁₂,det_one,one_mul]

def shift (H : Matrix ι ι ℤ) (e : big κ ≃ ι) (x : ι → ℤ) : Mat κ :=
  (S (-(x ∘ e)))ᵀ * H.submatrix e e * S (-(x ∘ e))

theorem detShift (H : Matrix ι ι ℤ) (e : big κ ≃ ι) (x : ι → ℤ) :
    (shift H e x).det = H.det := by
  simp [shift,det_mul,det_transpose,detS,det_submatrix_equiv_self]

omit [Fintype ι] [DecidableEq ι] in
theorem symShift (H : Matrix ι ι ℤ) (hs : Hᵀ = H) (e : big κ ≃ ι) (x : ι → ℤ) :
    (shift H e x)ᵀ = shift H e x := by
  have h : (H.submatrix e e)ᵀ = H.submatrix e e :=
    congrArg (fun K : Matrix ι ι ℤ => K.submatrix e e) hs
  rw [shift,transpose_mul,transpose_mul,transpose_transpose,h,Matrix.mul_assoc]

theorem detCut (H : Matrix ι ι ℤ) (e : big κ ≃ ι) (x : ι → ℤ) (hx : x (e o) = 1) :
    (shift H e x).toBlocks₂₂.det = Q H x := by
  rw [← cofactor,shift,adjugate_mul_distrib,adjugate_mul_distrib,
    ← adjugate_transpose,invS,← Matrix.mul_assoc,entry' ,← reQ H x e]
  have h : S (x ∘ e) o = x ∘ e := by
    funext j
    rcases j with a|a
    · simpa [S,o] using hx.symm
    · rfl
  rw [h];rfl
where
  entry' (A B : Mat κ) : (A * B.adjugate * Aᵀ) o o = A o ⬝ᵥ B.adjugate *ᵥ A o :=
    entry B A o o

omit [Fintype ι] [DecidableEq ι] in
theorem diagCut (H : Matrix ι ι ℤ) (hs : Hᵀ = H) (e : big κ ≃ ι) (x : ι → ℤ) (j : κ) :
    (shift H e x).toBlocks₂₂ j j =
      H (e (r j)) (e (r j)) - 2*x (e (r j))*H (e o) (e (r j)) +
        (x (e (r j)))^2*H (e o) (e o) := by
  have g : H (e (r j)) (e o) = H (e o) (e (r j)) := congrFun (congrFun hs _ ) _
  change (shift H e x) (r j) (r j) = _
  simp [shift,mul_apply,Fintype.sum_sum_type,S,r,o,Matrix.one_apply,replicateRow]
  unfold r o at g
  rw [g];ring

abbrev four := Int.castRingHom (ZMod 4)

def Same (H K : Matrix ι ι ℤ) : Prop := four.mapMatrix H = four.mapMatrix K

theorem sameDet {H K : Matrix ι ι ℤ} (h : Same H K) : H.det ≡ K.det [ZMOD 4] := by
  have e := congrArg Matrix.det h
  rw [← RingHom.map_det,← RingHom.map_det] at e
  exact (ZMod.intCast_eq_intCast_iff _ _ 4).mp e

theorem sameEntry {H K : Matrix ι ι ℤ} (h : Same H K) (i j : ι) :
    H i j ≡ K i j [ZMOD 4] :=
  (ZMod.intCast_eq_intCast_iff _ _ 4).mp (congrFun (congrFun h i) j)

theorem sameLive {H K : Matrix ι ι ℤ} (h : Same H K) (l : Live H) : Live K := by
  intro ne
  obtain ⟨i,hi⟩ := l ne
  have e := sameEntry h i i
  refine ⟨i,?_⟩
  unfold Int.ModEq at e
  rw [Int.odd_iff] at hi ⊢;omega

theorem sameCut {H K : Matrix ι ι ℤ} (h : Same H K) (e : big κ ≃ ι)
    {x y : ι → ℤ} (xy : ∀ j, x j ≡ y j [ZMOD 4]) :
    Same (shift H e x).toBlocks₂₂ (shift K e y).toBlocks₂₂ := by
  have s : four.mapMatrix (S (-(x ∘ e))) = four.mapMatrix (S (-(y ∘ e))) := by
    ext (a|a) (b|b)
    · rfl
    · exact (ZMod.intCast_eq_intCast_iff _ _ 4).mpr (xy _).neg
    · rfl
    · rfl
  have t : four.mapMatrix (S (-(x ∘ e)))ᵀ = four.mapMatrix (S (-(y ∘ e)))ᵀ :=
    congrArg Matrix.transpose s
  have u : four.mapMatrix (H.submatrix e e) = four.mapMatrix (K.submatrix e e) :=
    congrArg (fun L : Matrix ι ι (ZMod 4) => L.submatrix e e) h
  have a : Same (shift H e x) (shift K e y) := by
    unfold Same shift
    simp only [map_mul,s,t,u]
  exact congrArg (fun L : Matrix (big κ) (big κ) (ZMod 4) => L.toBlocks₂₂) a

theorem goodCut (H : Matrix ι ι ℤ) (hs : Hᵀ = H) (e : big κ ≃ ι)
    (x : ι → ℤ) (g : Good H (e o) x) :
    Live (shift H e x).toBlocks₂₂ ∧ Odd (shift H e x).toBlocks₂₂.det := by
  refine ⟨?_,by rw [detCut H e x g.1];exact g.2.1⟩
  rintro ⟨k⟩
  have nt : Nontrivial ι := ⟨e o,e (r k),e.injective.ne (by simp [o,r])⟩
  obtain ⟨j,hj,h⟩ := g.2.2 nt
  obtain ⟨a|a,rfl⟩ := e.surjective j
  · exact (hj rfl).elim
  · exact ⟨a,by rw [diagCut H hs];exact h⟩

end FirstPrimes.Shear
