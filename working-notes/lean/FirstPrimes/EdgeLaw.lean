import FirstPrimes.GridLaw

namespace FirstPrimes.EdgeLaw
open FirstPrimes.GridBoundary FirstPrimes.TripleLift FirstPrimes.DirectMove
open FirstPrimes.PeriodBridge FirstPrimes.FourTerm

theorem permute (n : ℕ) (hn : 0 < n) (a d v : ℤ)
    (e : (a:ZMod n)*d=1) :
    S n d v = ded (a*v) n := by
  letI : NeZero n := ⟨hn.ne'⟩
  have p : (0:ℚ) < n := by exact_mod_cast hn
  have h : D n d v = D n (a*v) 1 := by
    let u : (ZMod n)ˣ := ⟨a,d,e,(mul_comm _ _).trans e⟩
    rw [zm,zm]
    congr 1
    symm
    refine Fintype.sum_equiv (Units.mulLeft u) _ _ ?_
    intro i
    have h : Units.mulLeft u i = (a:ZMod n)*i := rfl
    rw [h,Int.cast_mul,Int.cast_one,one_mul,← mul_assoc (d:ZMod n),mul_comm (d:ZMod n),e,
      one_mul,← mul_assoc (v:ZMod n),mul_comm (v:ZMod n),mul_comm]
  rw [ded,← h,d_eq,mul_div_cancel_left₀ _ p.ne']

theorem weighted (a b : ℤ) (c d v : ℕ) (hc : 0 < c) (hd : 0 < d) (hv : 0 < v)
    (e : a*d-b*c=1) :
    12*D v c d = -3*(v:ℚ) + (v:ℚ)^2/(c*d) + (d:ℚ)/c*(v.gcd c:ℚ)^2 +
      (c:ℚ)/d*(v.gcd d:ℚ)^2 - 12*v*(ded (a*v) c - ded (b*v) d) := by
  have ac : (a:ZMod c)*(↑(d:ℤ):ZMod c)=1 := by
    simpa using congrArg (Int.cast (R:=ZMod c)) e
  have bd : (↑(-b):ZMod d)*(↑(c:ℤ):ZMod d)=1 := by
    simpa using congrArg (Int.cast (R:=ZMod d)) e
  have co : c.Coprime d := by
    have k := Nat.gcd_dvd_left c d
    have m := Nat.gcd_dvd_right c d
    have h := dvd_sub (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr m) a)
      (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr k) b)
    rw [e,Int.natCast_dvd,Int.natAbs_one,Nat.dvd_one] at h
    exact h
  have z : S d v c = S d c v := by
    unfold S
    apply Finset.sum_congr rfl
    exact fun _ _ => mul_comm _ _
  letI : NeZero d := ⟨hd.ne'⟩
  have neg : ded (-b*v) d = -ded (b*v) d := by
    rw [neg_mul,ded,negD,ded,neg_div]
  have h := GridLaw.three c d v hc hd hv co
  rw [z,permute c hc a _ _ ac,permute d hd (-b) _ _ bd,neg,Nat.gcd_comm d v] at h
  have cp : (0:ℚ) < c := by exact_mod_cast hc
  have dp : (0:ℚ) < d := by exact_mod_cast hd
  rw [d_eq]
  field_simp
  linear_combination h

theorem edge (a b : ℤ) (c d v : ℕ) (hc : 0 < c) (hd : 0 < d) (hv : 0 < v)
    (e : a*d-b*c=1) :
    12*D v c d =
      12*v*(ded (b*v) d-v*ded b d) - 12*v*(ded (a*v) c-v*ded a c) + 3*v*((v:ℚ)-1)
      + (d:ℚ)/c*((v.gcd c:ℚ)^2-(v:ℚ)^2) + (c:ℚ)/d*((v.gcd d:ℚ)^2-(v:ℚ)^2) := by
  have h := weighted a b c d 1 hc hd (by decide) e
  have z : D 1 c d = 0 := by simp [D,SawMove.A]
  rw [z] at h
  norm_num at h
  exact FinitePath.edge _ _ _ _ _ _ _ _ _ _ (weighted a b c d v hc hd hv e) (by norm_num;exact h)

end FirstPrimes.EdgeLaw
