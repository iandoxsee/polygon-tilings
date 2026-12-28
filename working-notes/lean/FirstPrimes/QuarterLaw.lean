import FirstPrimes.MovingLaw
noncomputable section
namespace FirstPrimes.QuarterLaw
open FirstPrimes.MovingCut FirstPrimes.PowerBasis FirstPrimes.TracePlaces FirstPrimes.UnitPoly
open FirstPrimes.RefNorm FirstPrimes.LatticeBridge FirstPrimes.TraceUnits
open FirstPrimes.TraceParity FirstPrimes.SineUnit FirstPrimes.SignAudit Finset
open FirstPrimes.Lucas FirstPrimes.TraceQuotient Polynomial
open scoped Real
variable {k m D D' j y : ℕ} {b v c w t r : ℤ} {s : Idx k ≃ ↥(places m)} {T : Z (Idx k)}

theorem ratio (hm : 3<m) (o : Odd m) (hj : j ∈ places m) (cy : y.Coprime m) :
    TraceQuotient.value (trace m j) (2*y) (m+2) = V (trace m j) (-1) y := by
  have cy' : (y:ℤ).natAbs.Coprime m := by simpa
  have a := SineUnit.nondiv (show ¬(m:ℤ) ∣ 2 by
    intro d;have := Int.le_of_dvd (by decide : (0:ℤ)<2) d;omega) cy'
  have g : Odd ((m:ℤ)+2) := by rw [Nat.odd_iff] at o;rw [Int.odd_iff];omega
  apply mul_right_cancel₀ (sine hm hj a).1
  rw [identity _ _ _ g,trace,cosine,S,S]
  push_cast
  have mp : (m:ℝ) ≠ 0 := by positivity
  have z : 2*(y:ℝ)*(m+2)*ang m j =
      2*(2*y*ang m j)+↑(y*j:ℕ)*(2*π) := by
    unfold ang;push_cast;field_simp;ring
  rw [z,Real.sin_add_nat_mul_two_pi,Real.sin_two_mul]
  rw [show (y:ℝ)*(2*ang m j) = 2*y*ang m j by ring]
  ring

theorem evaluate_trace {R : Type} [CommRing R] (z : R) (y : ℕ) :
    aeval z (V (X:ℤ[X]) (-1) y) = V z (-1) y := by
  simpa using mapV (aeval z (R:=ℤ)).toRingHom X y

theorem trace_unit (hm : 3<m) (o : Odd m) (h : Model (θ s) T) (cy : y.Coprime m) :
    IsUnit (aeval T (V (X:ℤ[X]) (-1) y)).det := by
  have cy' : (y:ℤ).natAbs.Coprime m := by simpa
  have a := SineUnit.nondiv (show ¬(m:ℤ) ∣ 2 by
    intro d;have := Int.le_of_dvd (by decide : (0:ℤ)<2) d;omega) cy'
  have g : Odd ((m:ℤ)+2) := by rw [Nat.odd_iff] at o;rw [Int.odd_iff];omega
  have cu : ((m:ℤ)+2).natAbs.Coprime m := by
    rw [← Nat.cast_ofNat (R:=ℤ),← Nat.cast_add,Int.natAbs_natCast]
    simpa [Nat.coprime_two_left] using o
  have eq : (aeval T (V (X:ℤ[X]) (-1) y)).det =
      (aeval T (TraceQuotient.value (X:ℤ[X]) (2*y) (m+2))).det := by
    apply Int.cast_injective (α:=ℝ)
    rw [det_value h,detEigen h (eval_left _ _ _ h.root (V (X:ℤ[X]) (-1) y))]
    exact prod_congr rfl fun i _ => (evaluate_trace _ _).trans (ratio hm o (s i).property cy).symm
  rw [eq]
  exact unit hm h a g cu

theorem compare (hm : 3<m) (o : Odd m) (cv : IsCoprime b v) (cw : IsCoprime c w)
    (bc : b ≡ c [ZMOD 4]) (vw : v ≡ w [ZMOD 4])
    (d : norm m b v = D) (d' : norm m c w = D')
    (e : b+v*t ≡ 0 [ZMOD (D:ℤ)]) (e' : c+w*r ≡ 0 [ZMOD (D':ℤ)])
    (cy : y.Coprime m) :
    jacobiSym (V t (-1) y) D * jacobiSym (V r (-1) y) D' =
      sign (∑ j ∈ places m, (cut m b v j + cut m c w j) * tone (V (trace m j) (-1) y)) ∧
      IsCoprime (V r (-1) y) (D':ℤ) := by
  obtain ⟨k,s,T,h⟩ := setup hm o
  have a : (H T b v).det.natAbs = D := by rw [realize h] at d;exact_mod_cast d
  have a' : (H T c w).det.natAbs = D' := by rw [realize h] at d';exact_mod_cast d'
  subst D D'
  obtain ⟨f,g⟩ := MixedSigns.compare h b v c w t r (V (X:ℤ[X]) (-1) y)
    (TraceParity.nonzero hm o h cv) (TraceParity.nonzero hm o h cw) bc vw
    (parity hm o h cv) (TraceParity.cop h cv) (TraceParity.cop h cw)
    (e.of_dvd (by simp)) (e'.of_dvd (by simp)) (trace_unit hm o h cy)
  rw [evaluate_trace,evaluate_trace] at f
  rw [evaluate_trace] at g
  refine ⟨?_,by simpa only [Int.isCoprime_iff_gcd_eq_one,Int.gcd,Int.natAbs_natCast] using g⟩
  rw [f,← sum_places s]
  apply congrArg sign
  refine sum_congr rfl fun i _ => ?_
  rw [evaluate_trace]
  rfl

theorem quarter (hm : 3<m) (hj : j ∈ places m) :
    cut m 0 1 j = if m < 4*j then 1 else 0 := by
  have a := ang_lt hm hj
  have hm' : (0:ℝ)<m := by positivity
  have g : trace m j < 0 ↔ m < 4*j := by
    unfold trace
    rw [show (0:ℝ) = 2 * Real.cos (π/2) by rw [Real.cos_pi_div_two,mul_zero],
        mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ)<2)]
    have z := Real.pi_pos
    rw [Real.strictAntiOn_cos.lt_iff_gt ⟨a.1,a.2.le⟩ ⟨by linarith,by linarith⟩]
    unfold ang
    rw [show 2*((j:ℝ)*π/m) = 2*j*π/m by ring,lt_div_iff₀ hm']
    have : π/2*(m:ℝ)<2*j*π ↔ (m:ℝ)<4*j := by
      nth_rw 1 [show π/2*(m:ℝ) = ((m:ℝ)/2)*π by ring]
      rw [mul_lt_mul_iff_left₀ z];constructor <;> intro <;> linarith
    rw [this]
    norm_cast
  simp [cut,tone,PhaseLaw.neg,g]

theorem split_law {P h : ℤ} (hm : 3<m) (o : Odd m) (cy : y.Coprime m)
    (cv : IsCoprime P h) (hp : P ≡ 0 [ZMOD 4]) (hh : h ≡ 1 [ZMOD 4])
    (large : 2*|h| < P) (d : MovingCut.norm m P (-h) = D)
    (e : P+(-h)*t ≡ 0 [ZMOD (D:ℤ)]) :
    jacobiSym (V t (-1) y) D =
      sign (∑ j ∈ places m, (if 4*j < m then 1 else 0 : ZMod 2) *
        tone (V (trace m j) (-1) y)) := by
  have nw : MovingCut.norm m 0 (-1) = ((1:ℕ):ℝ) := by
    have g := MovingLaw.trace_norm hm o
    simp [MovingCut.norm,Finset.abs_prod] at g ⊢
    exact g
  have a := (QuarterLaw.compare hm o cv.neg_right isCoprime_one_right.neg_right
    hp hh.neg d nw e (r:=0) (by simp) cy).1
  rw [jacobiSym.one_right,mul_one] at a
  rw [a]
  apply congrArg sign
  refine sum_congr rfl fun j hj => ?_
  have g : 2*|(h:ℝ)| < P := by exact_mod_cast large
  have l := TraceParity.range hm hj
  have z : 0 < (P:ℝ) + ((-h:ℤ):ℝ)*trace m j := by
    rw [Int.cast_neg,neg_mul,← sub_eq_add_neg,sub_pos]
    apply lt_of_le_of_lt (le_abs_self _)
    rw [abs_mul]
    nlinarith [abs_nonneg (h:ℝ),abs_lt.mpr l]
  have a0 : cut m P (-h) j = 0 := by simp only [cut,tone,PhaseLaw.neg,if_neg z.not_gt,Int.cast_zero]
  rw [a0,zero_add]
  have a1 : trace m j ≠ 0 := by
    have nw' := MovingLaw.trace_norm hm o
    simp [MovingCut.norm] at nw'
    intro q
    rw [prod_eq_zero hj q] at nw'
    norm_num at nw'
  have a2 := quarter hm hj
  have odd := Nat.odd_iff.mp o
  simp only [cut,tone,PhaseLaw.neg,Int.cast_neg,Int.cast_one,Int.cast_zero,zero_add,
    one_mul,neg_one_mul,neg_lt_zero] at a2 ⊢
  rcases lt_or_gt_of_ne a1 with neg|pos
  · have q : m < 4*j := by
      by_contra g; simp [neg,g] at a2
    simp [neg.not_gt,show ¬4*j<m by omega]
  · have q : 4*j < m := by
      by_contra g; simp [pos.not_gt,show m<4*j by omega] at a2
    simp [pos,q]

/-- The upper quarter, with each floor taken by integer division. -/
def upper (m : ℕ) (x : ℤ) : ZMod 2 :=
  ∑ j ∈ places m, (if m < 4*j then 1 else 0 : ZMod 2) * DropThree.term m x j

theorem upper_law {P h x u : ℤ} (hm : 3<m) (o : Odd m)
    (cv : IsCoprime P h) (hp : P ≡ 0 [ZMOD 4]) (hh : h ≡ 1 [ZMOD 4])
    (large : 2*|h| < P) (d : MovingCut.norm m P h = D)
    (e : P+h*t ≡ 0 [ZMOD (D:ℤ)])
    (nx : ¬ (m:ℤ) ∣ x) (ou : Odd u) (cu : u.natAbs.Coprime m) :
    jacobiSym (E t x u) D = sign (upper m (x*u) + upper m x) := by
  have a := MovingLaw.unit_case hm o cv isCoprime_one_right hp hh d
    (MovingLaw.trace_norm hm o) e nx ou cu false
  simp only [TraceUnits.eval,Bool.false_eq_true,if_false,mul_one] at a
  rw [a,corr,corr,upper,upper,← sum_add_distrib,← sum_add_distrib]
  apply congrArg sign
  refine sum_congr rfl fun j hj => ?_
  have g : 2*|(h:ℝ)| < P := by exact_mod_cast large
  have l := TraceParity.range hm hj
  have z : 0 < (P:ℝ) + (h:ℝ)*trace m j := by
    have e : |(h:ℝ)*trace m j| < P := by
      rw [abs_mul]
      nlinarith [abs_nonneg (h:ℝ),abs_lt.mpr l]
    linarith [(abs_lt.mp e).1]
  have a0 : cut m P h j = 0 := by simp only [cut,tone,PhaseLaw.neg,if_neg z.not_gt,Int.cast_zero]
  rw [a0,zero_mul,zero_add,quarter hm hj,← mul_add]
  rfl

end FirstPrimes.QuarterLaw
