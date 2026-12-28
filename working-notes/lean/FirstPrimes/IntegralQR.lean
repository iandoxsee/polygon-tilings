import FirstPrimes.Inertia

namespace FirstPrimes.IntegralQR
open Matrix FirstPrimes.Border FirstPrimes.Normal FirstPrimes.Shear
open FirstPrimes.Inertia FirstPrimes.SignedQR

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

structure Data (H : Matrix ι ι ℤ) (z : ι → ℤ) : Prop where
  sym : Hᵀ = H
  odd : Odd H.det
  cop : IsCoprime (Q H z) H.det

def Valid (H : Matrix ι ι ℤ) (n : ℕ) := Cert H n ∧ (H.det < 0 ↔ n % 2 = 1)
def half (n : ℕ) : ℤ := if n % 4 < 2 then 1 else -1
def ch (H : Matrix ι ι ℤ) (z : ι → ℤ) (n : ℕ) := jacobiSym (Q H z) H.det.natAbs * half n

theorem nz {a : ℤ} (h : Odd a) : a ≠ 0 := by rw [Int.odd_iff] at h;omega

theorem parity {n : ℕ} {b d : ℤ} (hb : Odd b) (hd : Odd d) (s : b < 0 ↔ n%2 = 1) :
    let m := n + if d*b < 0 then 1 else 0
    (d < 0 ↔ m%2 = 1) ∧ jump b d * half m = half n := by
  have h := nz hb
  have g := nz hd
  dsimp only
  unfold jump half
  simp only [mul_neg_iff]
  split_ifs <;> omega

theorem descend (A : Mat κ) (hs : Aᵀ = A) (ha : Odd A.det)
    (hb : Odd A.toBlocks₂₂.det) (hc : IsCoprime A.toBlocks₂₂.det A.det) :
    ∃ w, Data A.toBlocks₂₂ w ∧
      ∀ n, Valid A.toBlocks₂₂ n → ∃ m, Valid A m ∧
        jacobiSym A.toBlocks₂₂.det A.det.natAbs * half m =
          twist A.toBlocks₂₂.det A.det * ch A.toBlocks₂₂ w n := by
  let L := A.toBlocks₂₂
  let w := fun i => A o (r i)
  have eq : fromBlocks (of fun _ _ : Unit => A o o) (replicateRow Unit w)
      (replicateCol Unit w) L = A := by
    ext (i|i) (j|j)
    · rfl
    · rfl
    · exact congrFun (congrFun hs (r i)) o
    · rfl
  have e := single L (nz hb) (A o o) w
  rw [eq] at e
  change A.det = L.det * _ - Q L w at e
  refine ⟨w,⟨congrArg Matrix.toBlocks₂₂ hs,hb,?_⟩,?_⟩
  · obtain ⟨x,y,xy⟩ := hc
    change IsCoprime (Q L w) L.det
    refine ⟨-y,x+y*A o o,?_⟩
    rw [e] at xy
    change x * L.det + y * _ = 1 at xy
    rw [← xy];ring
  · rintro n ⟨hn,s⟩
    obtain ⟨pm,jm⟩ := parity hb ha s
    refine ⟨_,⟨up A hs (nz hb) hn,pm⟩,?_⟩
    have jm' := jac_eq (d := L.det) (a := Q L w) (b := -A.det)
      (by rw [Int.modEq_iff_dvd,e];exact ⟨-A o o,by ring⟩)
    unfold ch
    rw [signed _ _ hb ha,jm']
    rw [← jm]
    ring

theorem reduce (H : Matrix ι ι ℤ) (z : ι → ℤ) (h : Data H z)
    (e : big κ ≃ ι) (x : ι → ℤ) (hx : x (e o) = 1)
    (ho : Odd (shift H e x).toBlocks₂₂.det) :
    ∃ (L : Matrix κ κ ℤ) (w : κ → ℤ), Same (shift H e x).toBlocks₂₂ L ∧ Data L w ∧
      ∀ n, Valid L n → ∃ m, Valid H m ∧ ch H z m = twist L.det H.det * ch L w n := by
  obtain ⟨y,hy,yx,cy⟩ := Border.lift H h.sym h.odd x z h.cop (e o) hx
  have s := sameCut (H := H) (K := H) rfl e (fun j => (yx j).symm)
  have oy : Odd (shift H e y).toBlocks₂₂.det := by
    have se := sameDet s
    unfold Int.ModEq at se
    rw [Int.odd_iff] at ho ⊢;omega
  have a := detShift H e y
  have b := detCut H e y hy
  have g := independent H h.sym (nz h.odd) z y h.cop cy
  obtain ⟨w,d,p⟩ := descend (shift H e y) (symShift H h.sym e y) (a.symm ▸ h.odd)
    oy (by rw [a,b];exact cy)
  refine ⟨_,w,s,d,fun n hn => ?_⟩
  obtain ⟨m,⟨hm,pm⟩,eq⟩ := p n hn
  rw [a] at pm eq
  exact ⟨m,⟨unshift e y hm,pm⟩,by unfold ch;rw [g,← b];exact eq⟩

theorem sameOdd {H K : Matrix ι ι ℤ} (h : Same H K) (ho : Odd H.det) : Odd K.det := by
  have e := sameDet h
  unfold Int.ModEq at e
  rw [Int.odd_iff] at ho ⊢;omega

theorem induction (l : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (hl : Fintype.card ι = l)
    (H K : Matrix ι ι ℤ) (z v : ι → ℤ)
    (h : Data H z) (k : Data K v) (s : Same H K) (t : Live H) :
    ∃ n m, Valid H n ∧ Valid K m ∧ ch H z n = ch K v m := by
  induction l generalizing ι with
  | zero =>
    haveI := Fintype.card_eq_zero_iff.mp hl
    have a (L : Matrix ι ι ℤ) : Valid L 0 :=
      ⟨⟨0,0,by simp [count],Subsingleton.elim _ _⟩,by simp⟩
    exact ⟨0,0,a H,a K,by simp [ch,jacobiSym.one_right]⟩
  | succ l ih =>
    haveI : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i,x,g⟩ := Normal.choose H h.sym h.odd t
    let f : big (Fin l) ≃ ι := Fintype.equivOfCardEq (by simp [hl,big,add_comm])
    let e := f.trans (Equiv.swap (f o) i)
    have ei : e o = i := by simp [e]
    rw [← ei] at g
    obtain ⟨t₀,h₀⟩ := goodCut H h.sym e x g
    have s₀ := sameCut s e (x := x) (y := x) (fun _ => Int.ModEq.refl _)
    obtain ⟨L,w,p,d,r₁⟩ := reduce H z h e x g.1 h₀
    obtain ⟨M,u,q,b,r₂⟩ := reduce K v k e x g.1 (sameOdd s₀ h₀)
    have ss : Same L M := Eq.trans (Eq.symm p) (Eq.trans s₀ q)
    obtain ⟨n,m,hn,hm,eq⟩ := ih (Fin l) (Fintype.card_fin _) L M w u d b ss (sameLive p t₀)
    obtain ⟨a,ha,ea⟩ := r₁ n hn
    obtain ⟨c,hc,ec⟩ := r₂ m hm
    refine ⟨a,c,ha,hc,?_⟩
    have u₁ : L.det % 4 = M.det % 4 := sameDet ss
    have u₂ : H.det % 4 = K.det % 4 := sameDet s
    rw [ea,ec,eq,twist,twist,u₁,u₂]

def aug (H : Matrix ι ι ℤ) : Mat ι := fromBlocks 1 0 0 H
def extZero (x : ι → ℤ) : big ι → ℤ := Sum.elim (fun _ => 0) x

theorem detAug (H : Matrix ι ι ℤ) : (aug H).det = H.det := by simp [aug]

theorem extQ (H : Matrix ι ι ℤ) (x : ι → ℤ) (h : H.det ≠ 0) :
    Q (aug H) (extZero x) = Q H x := by
  have solve : aug H *ᵥ extZero (H.adjugate *ᵥ x) = H.det • extZero x := by
    have t := mulVec_mulVec x H H.adjugate
    rw [mul_adjugate,smul_mulVec,one_mulVec] at t
    ext (i|i)
    · simp [aug,extZero,mulVec,dotProduct,Fintype.sum_sum_type]
    · simpa [aug,extZero,mulVec,dotProduct,Fintype.sum_sum_type] using congrFun t i
  have e := congrArg (fun y => (aug H).adjugate *ᵥ y) solve
  dsimp only at e
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,detAug,mulVec_smul] at e
  have f := smul_right_injective _ h e
  unfold Q
  rw [← f]
  simp [extZero,dotProduct,Fintype.sum_sum_type]

theorem augData {H : Matrix ι ι ℤ} {z : ι → ℤ} (h : Data H z) :
    Data (aug H) (extZero z) := by
  exact ⟨by simp [aug,fromBlocks_transpose,h.sym],by rw [detAug];exact h.odd,
    by rw [extQ _ _ (nz h.odd),detAug];exact h.cop⟩

theorem augCert {H : Matrix ι ι ℤ} {n : ℕ} (h : Cert H n) : Cert (aug H) n := by
  have v : Cert (aug H).toBlocks₂₂ n := h
  have a := extra v 1 1 (by
    rw [transpose_one,Matrix.one_mul,Matrix.mul_one]
    ext (i|i) (j|j) <;> simp [aug,toBlocks₂₂])
  simpa [not_lt.mpr (zero_le_one : (0:ℝ) ≤ 1)] using a

theorem compare {H K : Matrix ι ι ℤ} {z v : ι → ℤ} {n m : ℕ}
    (h : Data H z) (k : Data K v) (s : Same H K)
    (a : Cert H n) (b : Cert K m) :
    ch H z n = ch K v m ∧ (H.det < 0 ↔ n%2 = 1) ∧ (K.det < 0 ↔ m%2 = 1) := by
  have u : Same (aug H) (aug K) := by
    unfold Same
    ext (i|i) (j|j)
    · rfl
    · rfl
    · rfl
    · exact congrFun (congrFun s i) j
  obtain ⟨l,p,⟨hl,el⟩,⟨hp,ep⟩,e⟩ :=
    induction _ _ rfl _ _ _ _ (augData h) (augData k) u (fun _ => ⟨o,by simp [aug,o]⟩)
  have x := Inertia.unique (nz (augData h).odd) hl (augCert a)
  have y := Inertia.unique (nz (augData k).odd) hp (augCert b)
  subst l p
  unfold ch at e ⊢
  rw [extQ _ _ (nz h.odd),extQ _ _ (nz k.odd),detAug,detAug] at e
  rw [detAug] at el ep
  exact ⟨e,el,ep⟩

end FirstPrimes.IntegralQR
