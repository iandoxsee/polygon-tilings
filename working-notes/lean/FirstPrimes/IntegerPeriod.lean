import FirstPrimes.DedekindMod

namespace FirstPrimes.IntegerPeriod
open FirstPrimes.DedekindMod FirstPrimes.PeriodBridge FirstPrimes.WeightPath
open FirstPrimes.LeafParity FirstPrimes.MobiusParity FirstPrimes.TripleLift
open FirstPrimes.TransferBits FirstPrimes.ColumnPath FirstPrimes.PathEight

variable {k : ℕ} {ps : List ℕ} {a : Col}

theorem term (ha : 0 < a.2) (o : Odd a.1) (co : a.1.natAbs.Coprime a.2.toNat)
    (v : ℕ) (hv : 0 < v) (dv : v ∣ a.2.toNat) :
    ∃ z : ℤ, -12*endpoint a v = (z:ℚ) := by
  let n := a.2.toNat
  let m := n/v
  have mn : n = v*m := (Nat.mul_div_cancel' dv).symm
  have d : m ∣ n := mn ▸ dvd_mul_left _ _
  have hn : 0 < n := by unfold n;omega
  have hm : 0 < m := Nat.pos_of_mul_pos_left (mn ▸ hn : 0 < v*m)
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  have c := co.coprime_dvd_right d
  obtain ⟨x,hx,ex⟩ := congruence a.1 o (unit_cast (v:=n) co)
  obtain ⟨y,hy,ey⟩ := congruence a.1 o (unit_cast (v:=m) c)
  have u := dvd_sub (dvd_trans (Int.natCast_dvd_natCast.mpr d) ex) ey
  rw [sub_sub_sub_cancel_right,← mul_sub,Int.natCast_dvd,Int.natAbs_mul] at u
  obtain ⟨t,ht⟩ := Int.natCast_dvd.mpr (c.symm.dvd_of_dvd_mul_left u)
  refine ⟨v*t,?_⟩
  change -12*((v:ℚ)*(D m a.1 1 / m) - (v:ℚ)^2*(D n a.1 1 / n)) = _
  have eq : (n:ℚ) = v*m := by exact_mod_cast mn
  have eh := congrArg (Int.cast (R:=ℚ)) ht
  have p : (0:ℚ) < m := by exact_mod_cast hm
  have r : (0:ℚ) < v := by exact_mod_cast hv
  push_cast at eh ⊢
  rw [show D m a.1 1 = (y:ℚ)/12 by linarith,show D n a.1 1 = (x:ℚ)/12 by linarith,
      eq,show (x:ℚ)=y+m*t by linarith]
  field_simp
  ring

theorem integral (l : Level k ps) (ha : 0 < a.2) (o : Odd a.1)
    (co : a.1.natAbs.Coprime a.2.toNat) (dv : (k:ℤ) ∣ a.2) :
    ∃ z : ℤ, R k ps a = (z:ℚ) := by
  have d : k ∣ a.2.toNat := Int.natCast_dvd_natCast.mp (by rw [Int.toNat_of_nonneg ha.le];exact dv)
  have h : OnCube (fun x => ∃ z : ℤ, -12*endpoint a (k/x.natAbs) = (z:ℚ)) (primes ps) 1 := by
    apply support l.pos (by simpa using l.dvd') (by decide) l.pos'
    intro x v hv eq
    have ez := congrArg Int.natAbs eq
    simp only [Int.natAbs_natCast,Int.natAbs_mul] at ez
    have hx : 0 < x.natAbs := Nat.pos_of_ne_zero (by
      intro he;rw [he,zero_mul] at ez;exact l.pos.ne' ez)
    rw [show k/x.natAbs=v by rw [ez,Nat.mul_div_cancel_left _ hx]]
    exact term ha o co v hv (dvd_trans (ez ▸ dvd_mul_left _ _) d)
  unfold R mob
  generalize primes ps = xs at *
  generalize (1:ℤ) = x at *
  induction xs generalizing x with
  | nil => exact h
  | cons p xs ih =>
    obtain ⟨h0,h1⟩ := h
    obtain ⟨z,hz⟩ := ih _ h0
    obtain ⟨w,hw⟩ := ih _ h1
    exact ⟨z-w,by rw [altQ,mul_sub,hz,hw,Int.cast_sub]⟩

theorem period_int (l : Level k ps) (ha : 0 < a.2) (o : Odd a.1)
    (co : a.1.natAbs.Coprime a.2.toNat) (dv : (k:ℤ) ∣ a.2) :
    ∃ z : ℤ, period k ps a = (z:ℚ) := by
  obtain ⟨x,hx⟩ := integral l ha o co dv
  have hh : half a = (a.1,2*a.2) := by
    have h : ColumnPath.flip a = true := by
      obtain ⟨u,hu⟩ := o
      simp [ColumnPath.flip];omega
    simp [half,h]
  have c : (half a).1.natAbs.Coprime (half a).2.toNat := by
    rw [hh]
    change a.1.natAbs.Coprime (2*a.2).toNat
    rw [show (2*a.2).toNat=2*a.2.toNat by omega,Nat.coprime_mul_iff_right]
    refine ⟨?_,co⟩
    apply Nat.Coprime.symm
    rw [Nat.prime_two.coprime_iff_not_dvd,← Int.natCast_dvd]
    obtain ⟨u,hu⟩ := o
    norm_num;omega
  obtain ⟨y,hy⟩ := integral l (a:=half a) (by rw [hh];dsimp;omega) (by rw [hh];exact o)
    c (by rw [hh];exact dvd_mul_of_dvd_right dv _)
  exact ⟨x-y,by rw [period,hx,hy,Int.cast_sub]⟩

theorem conclude (odd : Odd k) {r : ℚ} (int : ∃ n : ℤ, r = (n:ℚ))
    (h : ∃ z : ℤ, (k:ℚ)*r = 16*(z:ℚ)) : ∃ z : ℤ, r = 16*(z:ℚ) := by
  obtain ⟨n,rfl⟩ := int
  obtain ⟨z,hz⟩ := remove_odd odd n h
  exact ⟨z,by rw [hz];push_cast;rfl⟩

end FirstPrimes.IntegerPeriod
