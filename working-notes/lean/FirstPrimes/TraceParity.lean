import FirstPrimes.MixedSigns
import FirstPrimes.Unrestricted

noncomputable section
namespace FirstPrimes.TraceParity
open Matrix FirstPrimes.PowerBasis FirstPrimes.TracePlaces FirstPrimes.UnitPoly
open FirstPrimes.RefNorm FirstPrimes.LatticeBridge FirstPrimes.AdjSymbol Finset
open scoped Real

variable {k m j : ℕ} {b v c u : ℤ} {s : Idx k ≃ ↥(places m)} {T : Z (Idx k)}

theorem det_mod (T : Z (Idx k)) {n : ℕ} (hb : b ≡ c [ZMOD (n:ℤ)])
    (hv : v ≡ u [ZMOD (n:ℤ)]) :
    (A T b v).det ≡ (A T c u).det [ZMOD (n:ℤ)] := by
  have ss := @cast_smul (Idx k) _ _ (ZMod n) _
  unfold liftR at ss
  have e : (Int.castRingHom (ZMod n)).mapMatrix (A T b v) =
      (Int.castRingHom (ZMod n)).mapMatrix (A T c u) := by
    simp only [A,map_add,ss,(ZMod.intCast_eq_intCast_iff _ _ n).mpr hb,
      (ZMod.intCast_eq_intCast_iff _ _ n).mpr hv]
  have g := congrArg Matrix.det e
  rw [← RingHom.map_det,← RingHom.map_det] at g
  exact (ZMod.intCast_eq_intCast_iff _ _ n).mp g

theorem cop (h : Model (θ s) T) (hc : IsCoprime b v) :
    IsCoprime v (H T b v).det := by
  have e := det_mod T (n:=v.natAbs) (Int.ModEq.refl b)
    (show v ≡ 0 [ZMOD ↑v.natAbs] by rw [Int.modEq_iff_dvd,zero_sub,dvd_neg];simp)
  have g : (A T b 0).det = b^(k+1) := by
    rw [A,zero_smul,add_zero,det_smul,det_one,mul_one,Fintype.card_fin]
  rw [g] at e
  have a := transfer (e.of_dvd (show v ∣ (v.natAbs:ℤ) by simp)) hc.pow_left
  rw [isCoprime_comm,Int.isCoprime_iff_gcd_eq_one,Int.gcd,abs_det h]
  exact Int.isCoprime_iff_gcd_eq_one.mp a

theorem range (hm : 3<m) (hj : j ∈ places m) : -2 < trace m j ∧ trace m j < 2 := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have jp : 0 < j := (info hm (mem_filter.mp ((split m).symm ▸ hj : j ∈ _)).1).1
  have a := ang_lt hm hj
  have l := Real.cos_lt_cos_of_nonneg_of_le_pi a.1 le_rfl a.2
  have r := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl a.2.le
    (show 0 < 2 * ang m j by unfold ang;positivity)
  rw [Real.cos_pi] at l
  rw [Real.cos_zero] at r
  unfold TracePlaces.trace
  constructor <;> linarith

theorem edge (hm : 3<m) (o : Odd m) :
    ∏ j ∈ places m, (2+trace m j) = 1 := by
  have g := prod_perm o (fun j => 2-trace m j)
  have h : ∏ j ∈ places m, (2-trace m j) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi => (sub_pos.mpr (range hm hi).2).ne'
  apply mul_right_cancel₀ h
  rw [one_mul,← prod_mul_distrib]
  refine Eq.trans ?_ g.symm
  apply prod_congr rfl
  intro i hi
  rw [doub hm hi];ring

theorem parity (hm : 3<m) (o : Odd m) (h : Model (θ s) T)
    (hc : IsCoprime b v) : Odd (H T b v).det := by
  have aux (c u : ℤ) (e : (A T c u).det = 1) (p : b % 2 = c % 2) (q : v % 2 = u % 2) :
      Odd (H T b v).det := by
    have f := det_mod T (n:=2) (b:=b) (c:=c) (v:=v) (u:=u) p q
    rw [e] at f
    have g : (A T b v).det % 2 = 1 := f
    have z := abs_det h b v
    rw [Int.odd_iff];omega
  by_cases q : v%2=1
  · by_cases p : b%2=1
    · apply aux (-1) 1 _ (by omega) (by omega)
      apply Int.cast_injective (α:=ℝ)
      rw [RefNorm.norm h];simpa using left_unit hm o
    · apply aux 2 1 _ (by omega) (by omega)
      apply Int.cast_injective (α:=ℝ)
      rw [RefNorm.norm h];simpa using edge hm o
  · have p : b%2=1 := by
      obtain ⟨x,y,e⟩ := hc
      by_contra hn
      obtain ⟨l,hl⟩ : 2 ∣ b := by omega
      obtain ⟨r,hr⟩ : 2 ∣ v := by omega
      have g : (2:ℤ) ∣ 1 := ⟨x*l+y*r,by rw [hl,hr] at e;linear_combination -e⟩
      contradiction
    exact aux 1 0 (by simp [A]) p (by omega)

theorem nonzero (hm : 3<m) (o : Odd m) (h : Model (θ s) T)
    (hc : IsCoprime b v) (i : Idx k) : GlobalQR.value (θ s) b v i ≠ 0 := by
  have g := detEigen h (action h b v)
  intro e
  unfold GlobalQR.value at e
  rw [prod_eq_zero (mem_univ i) e] at g
  have d := IntegralQR.nz (parity hm o h hc)
  rw [H,det_mul,Int.cast_eq_zero.mp g,mul_zero] at d
  contradiction

end FirstPrimes.TraceParity
