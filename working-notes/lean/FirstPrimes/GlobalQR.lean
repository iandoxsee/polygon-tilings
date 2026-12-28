import FirstPrimes.PhaseLaw

noncomputable section
namespace FirstPrimes.GlobalQR
open Matrix Polynomial FirstPrimes.Border FirstPrimes.Inertia FirstPrimes.IntegralQR
open FirstPrimes.PhaseLaw FirstPrimes.Shear FirstPrimes.AdjSymbol FirstPrimes.PowerBasis
open FirstPrimes.TraceUnits
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} {θ : Idx k → ℝ} {T : Z (Idx k)}

def value (θ : Idx k → ℝ) (b v : ℤ) := fun i => (b:ℝ) + v * θ i

theorem nonzero (h : Model θ T) (i : Idx k) : weights θ i ≠ 0 := by
  have g := congrArg Matrix.det (gram h)
  rw [← RingHom.map_det,det_mul,det_mul,det_diagonal] at g
  intro e
  rw [Finset.prod_eq_zero (Finset.mem_univ i) e,mul_zero,zero_mul] at g
  exact (unitW h).ne_zero (Int.cast_eq_zero.mp g)

theorem shape {L : Z ι} {X : Matrix ι ι ℝ} {c : ι → ℝ}
    (a : cast.mapMatrix L = Xᵀ * diagonal c * X) :
    Lᵀ = L ∧ Cert L (count c) := by
  refine ⟨?_,⟨c,X,rfl,a⟩⟩
  have e : (cast.mapMatrix L)ᵀ = cast.mapMatrix L := by
    rw [a,transpose_mul,transpose_mul,diagonal_transpose,transpose_transpose,Matrix.mul_assoc]
  ext i j
  exact Int.cast_injective (α := ℝ) (congrFun (congrFun e i) j)

theorem form (h : Model θ T) (b v : ℤ) :
    cast.mapMatrix (H T b v) =
      (U θ)ᵀ * diagonal (fun i => weights θ i * value θ b v i) * U θ := by
  rw [H,map_mul,gram h,Matrix.mul_assoc,action h,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (diagonal _) (diagonal _),diagonal_mul_diagonal];rfl

theorem twisted (h : Model θ T) (b v : ℤ) (p : ℤ[X]) :
    cast.mapMatrix (H T b v * aeval T p) =
      (U θ)ᵀ * diagonal (fun i => weights θ i * value θ b v i * aeval (θ i) p) * U θ := by
  have a : U θ * cast.mapMatrix (aeval T p) = _ := eval_left T _ _ h.root p
  rw [map_mul,form h,Matrix.mul_assoc,a,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (diagonal _) (diagonal _),diagonal_mul_diagonal]

theorem residue (T : Z (Idx k)) {b v c u : ℤ} (hb : b ≡ c [ZMOD 4])
    (hv : v ≡ u [ZMOD 4]) : Same (H T b v) (H T c u) := by
  unfold Same H
  have ss := @cast_smul (Idx k) _ _ (ZMod 4) _
  unfold liftR at ss
  simp only [A,map_mul,map_add,four,ss,
    (ZMod.intCast_eq_intCast_iff _ _ 4).mpr hb,(ZMod.intCast_eq_intCast_iff _ _ 4).mpr hv]

theorem ratio {L M F : Z ι} {z : ι → ℤ} {x y : ℤ} {n m l r : ℕ}
    (u : IsUnit F.det) (s : Same L M) (a : Data L z) (b : Data M z)
    (c : Data (L*F) z) (d : Data (M*F) z)
    (g : Cert L n) (h : Cert M m) (i : Cert (L*F) l) (j : Cert (M*F) r)
    (v : jacobiSym x L.det.natAbs * jacobiSym (Q (L*F) z) L.det.natAbs =
      jacobiSym F.det L.det.natAbs * jacobiSym (Q L z) L.det.natAbs)
    (w : jacobiSym y M.det.natAbs * jacobiSym (Q (M*F) z) M.det.natAbs =
      jacobiSym F.det M.det.natAbs * jacobiSym (Q M z) M.det.natAbs) :
    jacobiSym x L.det.natAbs * jacobiSym y M.det.natAbs =
      wave ((l:ℤ)-n)*wave ((r:ℤ)-m) := by
  have st : Same (L*F) (M*F) := by
    unfold Same at *
    rw [map_mul,map_mul,s]
  obtain ⟨e,en,em⟩ := IntegralQR.compare a b s g h
  obtain ⟨f,el,er⟩ := IntegralQR.compare c d st i j
  have p := square c.cop
  have q := square d.cop
  unfold ch at e f
  rw [det_mul,abs_unit u,det_mul,abs_unit u] at f
  rw [det_mul] at el er
  rw [det_mul,abs_unit u] at p q
  have t := combine (square b.cop) p q e f v w
  rw [t,phase a.odd u en el,phase b.odd u em er]
  have eq : L.det%4 = M.det%4 := sameDet s
  rw [base,base,eq]
  split <;> ring

theorem odd_mul {a v : ℤ} (o : Odd a) (u : IsUnit v) : Odd (a*v) := by
  rcases Int.isUnit_iff.mp u with rfl|rfl <;> simp [o]

theorem global (h : Model θ T) (b v c u t t' : ℤ) (p : ℤ[X])
    (pos : ∀ i, 0 < value θ b v i) (cn : ∀ i, value θ c u i ≠ 0)
    (hb : b ≡ c [ZMOD 4]) (hv : v ≡ u [ZMOD 4])
    (o : Odd (H T b v).det) (cv : IsCoprime v (H T b v).det)
    (cu : IsCoprime u (H T c u).det)
    (e : b+v*t ≡ 0 [ZMOD (H T b v).det]) (j : c+u*t' ≡ 0 [ZMOD (H T c u).det])
    (fu : IsUnit (aeval T p).det) :
    jacobiSym (aeval t p) (H T b v).det.natAbs * jacobiSym (aeval t' p) (H T c u).det.natAbs =
      sign (∑ i, (↑(neg (value θ c u i)):ZMod 2) * ↑(neg (aeval (θ i) p))) ∧
      IsCoprime (aeval t' p) (H T c u).det := by
  have s := residue T hb hv
  have o' := sameOdd s o
  obtain ⟨lc,lc',_,l⟩ := localLaw h rfl cv e p fu
  obtain ⟨mc,mc',cy,m⟩ := localLaw h rfl cu j p fu
  have a := shape (form h b v)
  have b' := shape (form h c u)
  have d := shape (twisted h b v p)
  have f := shape (twisted h c u p)
  refine ⟨?_,cy⟩
  have r := ratio fu s ⟨a.1,o,lc⟩ ⟨b'.1,o',mc⟩
    ⟨d.1,by rw [det_mul];exact odd_mul o fu,lc'⟩
    ⟨f.1,by rw [det_mul];exact odd_mul o' fu,mc'⟩ a.2 b'.2 d.2 f.2 l m
  rw [r]
  apply compare_waves _ _ _ _ (nonzero h) pos cn
  intro i hi
  have g := detEigen h (eval_left T _ _ h.root p)
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hi] at g
  exact fu.ne_zero (Int.cast_eq_zero.mp g)

end FirstPrimes.GlobalQR
