import FirstPrimes.PowerBasis

noncomputable section
namespace FirstPrimes.AdjSymbol
open Matrix Polynomial FirstPrimes.PowerBasis FirstPrimes.Border FirstPrimes.IntegralQR
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d b v t : ℤ} {k : ℕ}
variable {θ : Idx k → ℝ} {T : Z (Idx k)}

theorem cast_smul {R : Type} [CommRing R] (a : ℤ) (L : Z ι) :
    liftR (R:=R) (a • L) = (a:R) • liftR (R:=R) L := by
  ext i j
  change (↑((a • L) i j):R) = _
  rw [Matrix.smul_apply,smul_eq_mul,Int.cast_mul,Matrix.smul_apply,smul_eq_mul];rfl

theorem unit_cast (a : ℤ) (h : IsCoprime a d) : IsUnit (a : ZMod d.natAbs) := by
  obtain ⟨x,y,r⟩ := h
  have e : (d : ZMod d.natAbs) = 0 := by simp [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have f := congrArg (Int.castRingHom (ZMod d.natAbs)) r
  simp only [map_add,map_mul,Int.coe_castRingHom,e,mul_zero,add_zero,map_one] at f
  exact isUnit_iff_exists_inv'.mpr ⟨x,f⟩

theorem kernel (h : Model θ T) (hd : (H T b v).det = d) (hv : IsCoprime v d)
    (e : b+v*t ≡ 0 [ZMOD d]) :
    let L := liftR (R := ZMod d.natAbs) (H T b v).adjugate
    liftR T * L = (t:ZMod d.natAbs) • L := by
  intro L
  let f : Z (Idx k) →+* Matrix (Idx k) (Idx k) (ZMod d.natAbs) := (Int.castRingHom _).mapMatrix
  have n : (d : ZMod d.natAbs) = 0 := by simp [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have s : W T * A T b v * (H T b v).adjugate = d • 1 := by
    rw [← hd];exact mul_adjugate _
  have m := congrArg f s
  change liftR (R := ZMod d.natAbs) _ = liftR _ at m
  rw [cast_smul,n,zero_smul,Matrix.mul_assoc,liftR,map_mul] at m
  have u : IsUnit (f (W T)) := ((Matrix.isUnit_iff_isUnit_det _).mpr (unitW h)).map f
  have a : f (A T b v) * L = 0 := by
    apply u.mul_right_inj.mp
    rw [Matrix.mul_zero]
    rw [map_mul] at m
    exact m
  have r : ((b+v*t:ℤ):ZMod d.natAbs) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have g := e.dvd
    rw [zero_sub,dvd_neg] at g
    simpa using g
  rw [Int.cast_add,Int.cast_mul,add_eq_zero_iff_eq_neg] at r
  change liftR (A T b v) * L = 0 at a
  have ss := @cast_smul (Idx k) _ _ (ZMod d.natAbs) _
  unfold liftR at ss
  rw [A,liftR,map_add,ss,ss,map_one,Matrix.add_mul,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.one_mul,r,neg_smul,MulAction.mul_smul,neg_add_eq_zero] at a
  exact (unit_cast v hv).smul_left_cancel.mp a.symm

theorem changeQ (h : Model θ T) (hd : (H T b v).det = d) (hv : IsCoprime v d)
    (e : b+v*t ≡ 0 [ZMOD d]) (p : ℤ[X]) :
    let F := aeval T p
    aeval t p * Q (H T b v * F) (z k) ≡ F.det * Q (H T b v) (z k) [ZMOD d] := by
  intro F
  let L := H T b v
  let f : Z (Idx k) →+* Matrix (Idx k) (Idx k) (ZMod d.natAbs) := (Int.castRingHom _).mapMatrix
  have a := eval_right T _ _ (kernel h hd hv e) p
  have t' : aeval (t : ZMod d.natAbs) p = (↑(aeval t p) : ZMod d.natAbs) := by
    clear a F
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add,hp,hq,Int.cast_add]
    | monomial n a => simp [← C_mul_X_pow_eq_monomial]
  rw [t'] at a
  change f F * f L.adjugate = _ at a
  have r := congrArg (fun M => f F.adjugate * M) a
  dsimp only at r
  rw [← Matrix.mul_assoc,← map_mul,adjugate_mul,Matrix.mul_smul] at r
  have v₁ : f (F.det • 1) = (F.det:ZMod d.natAbs) • 1 := by
    change liftR _ = _
    rw [cast_smul,liftR,map_one]
  rw [v₁,Matrix.smul_mul,Matrix.one_mul] at r
  have rr := congrFun (congrFun r.symm (last k)) (last k)
  simp only [Q,z,single_dotProduct,one_mul,mulVec_single_one,col_apply,adjugate_mul_distrib]
  have g : aeval t p * (F.adjugate * L.adjugate) (last k) (last k) ≡
      F.det * L.adjugate (last k) (last k) [ZMOD ↑d.natAbs] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_mul]
    change _ * (f (F.adjugate * L.adjugate)) _ _ = _
    rw [map_mul]
    exact rr
  exact g.of_dvd (by simp)

theorem transfer {a c d : ℤ} (e : a ≡ c [ZMOD d]) (hc : IsCoprime c d) : IsCoprime a d := by
  obtain ⟨x,y,r⟩ := hc
  obtain ⟨l,hl⟩ := e.dvd
  refine ⟨x,y+x*l,?_⟩
  rw [← r]
  linear_combination -x*hl

theorem abs_unit {u : ℤ} (hu : IsUnit u) (d : ℤ) : (d*u).natAbs = d.natAbs := by
  rcases Int.isUnit_iff.mp hu with rfl|rfl <;> simp

theorem localLaw (h : Model θ T) (hd : (H T b v).det = d) (hv : IsCoprime v d)
    (e : b+v*t ≡ 0 [ZMOD d]) (p : ℤ[X]) (fu : IsUnit (aeval T p).det) :
    let F := aeval T p
    let L := H T b v
    IsCoprime (Q L (z k)) d ∧ IsCoprime (Q (L * F) (z k)) (L * F).det ∧
    IsCoprime (aeval t p) d ∧
    jacobiSym (aeval t p) d.natAbs * jacobiSym (Q (L*F) (z k)) d.natAbs =
      jacobiSym F.det d.natAbs * jacobiSym (Q L (z k)) d.natAbs := by
  intro F L
  have g : IsCoprime (Q L (z k)) d := hv.pow_left.of_isCoprime_of_dvd_left (qvalue h b v).dvd
  have u : IsCoprime F.det d := by
    obtain ⟨a,ha⟩ := isUnit_iff_exists_inv'.mp fu
    exact ⟨a,0,by rw [zero_mul,add_zero];exact ha⟩
  have m := changeQ h hd hv e p
  dsimp only at m
  have c := transfer m (u.mul_left g)
  refine ⟨g,?_,c.of_mul_left_left,?_⟩
  · rw [det_mul,show L.det = d from hd]
    rcases Int.isUnit_iff.mp (show IsUnit F.det from fu) with f|f
    · rw [f,mul_one];exact c.of_mul_left_right
    · rw [f,mul_neg_one];exact c.of_mul_left_right.neg_right
  · simpa only [jacobiSym.mul_left] using jac_eq m

end FirstPrimes.AdjSymbol
