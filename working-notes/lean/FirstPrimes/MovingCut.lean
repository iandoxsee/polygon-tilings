import FirstPrimes.TraceParity

/-! A Jacobi-symbol identity for arbitrary primitive linear forms in
the real traces at odd conductor. The norm denotes the absolute norm,
including when the form takes both signs at the real embeddings. -/
noncomputable section
namespace FirstPrimes.MovingCut
open FirstPrimes.PowerBasis FirstPrimes.TracePlaces FirstPrimes.UnitPoly
open FirstPrimes.RefNorm FirstPrimes.LatticeBridge FirstPrimes.TraceUnits
open FirstPrimes.TraceParity FirstPrimes.SineUnit FirstPrimes.SignAudit Finset

variable {k m D D' : ℕ} {b v c w t r x u : ℤ} {s : Idx k ≃ ↥(places m)} {T : Z (Idx k)}

def norm (m : ℕ) (b v : ℤ) := |∏ j ∈ places m, ((b:ℝ)+v*trace m j)|
def cut (m : ℕ) (b v : ℤ) (j : ℕ) := tone ((b:ℝ)+v*trace m j)
def corr (m : ℕ) (b v x u : ℤ) (both : Bool) :=
  ∑ j ∈ places m, cut m b v j * bits m x u both j

theorem setup (hm : 3<m) (o : Odd m) :
    ∃ (k : ℕ) (s : Idx k ≃ ↥(places m)) (T : Z (Idx k)), Model (θ s) T := by
  have p : 0 < (places m).card :=
    Finset.card_pos.mpr ⟨1,Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega),Nat.coprime_one_right _,by omega⟩⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  let s : Idx k ≃ ↥(places m) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hk])
  exact ⟨k,s,TracePlaces.model hm o s⟩

theorem realize (h : Model (θ s) T) (b v : ℤ) :
    norm m b v = ((H T b v).det.natAbs:ℝ) := by
  rw [norm,← RefNorm.norm h,abs_det h,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem arithmetic (hm : 3<m) (o : Odd m) (cv : IsCoprime b v) :
    ∃ D : ℕ, norm m b v = D ∧ Odd D ∧ IsCoprime v (D:ℤ) ∧
      ∃ t : ℤ, b+v*t ≡ 0 [ZMOD (D:ℤ)] := by
  obtain ⟨k,s,T,h⟩ := setup hm o
  have od := parity hm o h cv
  have co := TraceParity.cop h cv
  let D := (H T b v).det.natAbs
  have c : IsCoprime v (D:ℤ) := by
    simpa only [Int.isCoprime_iff_gcd_eq_one,Int.gcd,Int.natAbs_natCast] using co
  refine ⟨D,realize h b v,Nat.odd_iff.mpr (by rw [Int.odd_iff] at od;unfold D;omega),c,?_⟩
  obtain ⟨a,y,eq⟩ := c
  exact ⟨-a*b,Int.modEq_iff_dvd.mpr ⟨-b*y,by linear_combination b*eq⟩⟩

theorem compare (hm : 3<m) (o : Odd m) (cv : IsCoprime b v) (cw : IsCoprime c w)
    (bc : b ≡ c [ZMOD 4]) (vw : v ≡ w [ZMOD 4])
    (d : norm m b v = D) (d' : norm m c w = D')
    (e : b+v*t ≡ 0 [ZMOD (D:ℤ)]) (e' : c+w*r ≡ 0 [ZMOD (D':ℤ)])
    (nx : ¬ (m:ℤ) ∣ x) (ou : Odd u) (cu : u.natAbs.Coprime m) (both : Bool) :
    jacobiSym (eval t m both x u) D * jacobiSym (eval r m both x u) D' =
      sign (corr m b v x u both + corr m c w x u both) ∧
      IsCoprime (eval r m both x u) (D':ℤ) := by
  obtain ⟨k,s,T,h⟩ := setup hm o
  have a : (H T b v).det.natAbs = D := by rw [realize h] at d;exact_mod_cast d
  have a' : (H T c w).det.natAbs = D' := by rw [realize h] at d';exact_mod_cast d'
  subst D D'
  obtain ⟨f,g⟩ := MixedSigns.compare h b v c w t r (poly m both x u)
    (TraceParity.nonzero hm o h cv) (TraceParity.nonzero hm o h cw) bc vw
    (parity hm o h cv) (TraceParity.cop h cv) (TraceParity.cop h cw)
    (e.of_dvd (by simp)) (e'.of_dvd (by simp)) (unit_poly hm o h nx ou cu both)
  rw [apply_int,apply_int] at f
  rw [apply_int] at g
  refine ⟨?_,by simpa only [Int.isCoprime_iff_gcd_eq_one,Int.gcd,Int.natAbs_natCast] using g⟩
  rw [f,corr,corr,← sum_add_distrib,← sum_places s]
  apply congrArg sign
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_mul,← apply_sign hm o (s i).property nx ou cu both]
  rfl

end FirstPrimes.MovingCut
