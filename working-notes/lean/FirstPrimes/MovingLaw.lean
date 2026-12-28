import FirstPrimes.MovingCut
noncomputable section
namespace FirstPrimes.MovingLaw
open FirstPrimes.MovingCut FirstPrimes.PowerBasis FirstPrimes.TracePlaces FirstPrimes.UnitPoly
open FirstPrimes.RefNorm FirstPrimes.LatticeBridge FirstPrimes.TraceUnits
open FirstPrimes.TraceParity FirstPrimes.SineUnit FirstPrimes.SignAudit Finset
variable {m D : ℕ} {b v c w t x u : ℤ}

theorem odd_case (hm : 3<m) (o : Odd m) (cv : IsCoprime b v)
    (hb : b ≡ -1 [ZMOD 4]) (ov : Odd v)
    (d : MovingCut.norm m b v = D) (e : b+v*t ≡ 0 [ZMOD (D:ℤ)])
    (nx : ¬ (m:ℤ) ∣ x) (ou : Odd u) (cu : u.natAbs.Coprime m) :
    let both := decide (v%4=3)
    jacobiSym (eval t m both x u) D =
      sign (corr m b v x u both + (interval m (x*u) + interval m x)) := by
  intro both
  obtain ⟨k,s,T,h⟩ := setup hm o
  let w := RefNorm.slope both
  have hv : v ≡ w [ZMOD 4] := by
    rw [Int.odd_iff] at ov
    unfold w RefNorm.slope both Int.ModEq
    simp only [decide_eq_true_eq]
    split <;> omega
  have cw : IsCoprime (-1:ℤ) w := isCoprime_one_left.neg_left
  have e' : -1+w*w ≡ 0 [ZMOD ((H T (-1) w).det.natAbs:ℤ)] := by
    rw [show -1+w*w = 0 by unfold w RefNorm.slope;split <;> decide]
  obtain ⟨a,q⟩ := MovingCut.compare hm o cv cw hb hv d (realize h (-1) w) e e' nx ou cu both
  have g : IsCoprime (Polynomial.aeval w (poly m both x u)) (H T (-1) w).det := by
    rw [apply_int]
    simpa only [Int.isCoprime_iff_gcd_eq_one,Int.gcd,Int.natAbs_natCast] using q
  have z := RefNorm.jacobi hm o h both g
  rw [apply_int] at z
  rw [z,mul_one] at a
  rw [a,← recover hm o nx ou cu both]
  apply congrArg sign
  apply congrArg (corr m b v x u both + ·)
  refine sum_congr rfl fun j hj => ?_
  exact congrArg (· * bits m x u both j) (LucasNorm.ref_sign hm o hj both).2

theorem unit_case (hm : 3<m) (o : Odd m) (cv : IsCoprime b v) (cw : IsCoprime c w)
    (bc : b ≡ c [ZMOD 4]) (vw : v ≡ w [ZMOD 4])
    (d : MovingCut.norm m b v = D) (d' : MovingCut.norm m c w = 1)
    (e : b+v*t ≡ 0 [ZMOD (D:ℤ)])
    (nx : ¬ (m:ℤ) ∣ x) (ou : Odd u) (cu : u.natAbs.Coprime m) (both : Bool) :
    jacobiSym (eval t m both x u) D =
      sign (corr m b v x u both + corr m c w x u both) := by
  have g := (MovingCut.compare hm o cv cw bc vw d
    (D':=1) (by simpa using d') e (r:=0) (by simp [Int.modEq_iff_dvd]) nx ou cu both).1
  simpa using g

theorem trace_norm (hm : 3<m) (o : Odd m) : MovingCut.norm m 0 1 = 1 := by
  have a := edge hm o
  rw [prod_perm o (fun j => 2+trace m j)] at a
  have g : (∏ j ∈ places m, trace m j)^2 = 1 := by
    rw [← prod_pow,← a]
    refine prod_congr rfl fun j hj => ?_
    rw [doub hm hj];ring
  simp only [MovingCut.norm,Int.cast_zero,Int.cast_one,one_mul,zero_add]
  rcases sq_eq_one_iff.mp g with h|h <;> simp [h]

open FirstPrimes.ExplicitComparison FirstPrimes.Lucas

theorem lucas_coprime {P C : ℤ} (cp : IsCoprime P C) (a : ℕ) :
    IsCoprime (B P C a) (coeff C a) := by
  have c := LinearIdeal.companion P C cp (V P C) rfl (fun j => V.eq_3 _ _ j)
    (2^(a-1)*2) (by positivity)
  unfold B coeff
  split
  · exact c
  · exact c.neg_right.pow_right

/-- The corrected formula, with no real-root or positivity hypothesis. -/
theorem lucas {P C : ℤ} (cp : IsCoprime P C) (op : Odd P) (oc : Odd C)
    (a : ℕ) (hm : 3<m) (o : Odd m) :
    let b := B P C a
    let v := coeff C a
    let both := decide (v%4=3)
    ∃ (D : ℕ) (t : ℤ), MovingCut.norm m b v = D ∧ Odd D ∧
      b+v*t ≡ 0 [ZMOD (D:ℤ)] ∧
      ∀ x u : ℤ, ¬ (m:ℤ) ∣ x → Odd u → u.natAbs.Coprime m →
        jacobiSym (eval t m both x u) D =
          sign (corr m b v x u both + (interval m (x*u) + interval m x)) := by
  intro b v both
  have cv := lucas_coprime cp a
  obtain ⟨D,d,od,_,t,e⟩ := arithmetic hm o cv
  have ov : Odd v := by unfold v coeff;split;exact oc;exact oc.neg.pow
  have h (j : ℕ) : Odd (V P C (2^j)) := by
    induction j with
    | zero => simpa [V] using op
    | succ j ih =>
      rw [pow_succ,doubling]
      obtain ⟨k,hk⟩ := ih
      exact ⟨2*k*k+2*k-(-C)^(2^j),by rw [hk];ring⟩
  have hb : b ≡ -1 [ZMOD 4] := by
    obtain ⟨k,hk⟩ := h (a-1)
    obtain ⟨l,hl⟩ := (show Odd ((-C)^(2^(a-1))) from oc.neg.pow)
    unfold b B
    rw [doubling,hk,hl,Int.modEq_iff_dvd]
    exact ⟨-(k*k+k-l),by ring⟩
  exact ⟨D,t,d,od,e,fun _ _ nx ou cu => odd_case hm o cv hb ov d e nx ou cu⟩

end FirstPrimes.MovingLaw
