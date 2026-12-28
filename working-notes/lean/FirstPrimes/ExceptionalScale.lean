import FirstPrimes.ExceptionalOrbit

namespace FirstPrimes.ExceptionalScale
open FirstPrimes.ResidueMoves FirstPrimes.FloorBoundary FirstPrimes.ClassReduction
open FirstPrimes.TransferBits FirstPrimes.VanishingBridge FirstPrimes.ExceptionalOrbit
open FirstPrimes.Adjacent FirstPrimes.ThreeCharacter FirstPrimes.NormalizePair
open FirstPrimes.LeafParity

variable {k d q : ℕ} {ps : List ℕ} [Fact q.Prime]

theorem scale (up : Level (3*k) (3::ps)) (no : ¬ 3 ∣ k)
    (a b : ℤ) (ha : a%3 ≠ 0) (hb : b%3 = 0) (co : b.natAbs.Coprime k) :
    ∃ u : ℕ, u.Coprime k ∧ ((u:ℤ)*a)%3 ≠ 0 ∧ (u:ℤ)*b ≡ 3 [ZMOD (↑(3*k:ℕ):ℤ)] ∧
      addThree k ps a b = addThree k ps (u*a) 3 := by
  letI : NeZero (3*k) := ⟨up.pos.ne'⟩
  obtain ⟨m,nd,ed⟩ := lift 3 k no b (Int.dvd_iff_emod_eq_zero.mpr hb)
  rw [Nat.coprime_iff_gcd_eq_one,gcd_eq (ed.of_dvd (Int.natCast_dvd_natCast.mpr
      (dvd_mul_left k 3))),Int.natAbs_mul,Int.natAbs_natCast,
      (Nat.prime_three.coprime_iff_not_dvd.mpr no).gcd_mul_left_cancel] at co
  have cd : m.natAbs.Coprime (3*k) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.prime_three.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr nd)).symm,co⟩
  let v := (unit_cast cd).unit⁻¹
  let u := (v:ZMod (3*k)).val
  have eu : (u:ZMod (3*k)) = v := ZMod.natCast_zmod_val _
  have cu : u.Coprime (3*k) := (ZMod.isUnit_iff_coprime _ _).mp (eu.symm ▸ v.isUnit)
  have be : (u:ℤ)*b ≡ 3 [ZMOD (↑(3*k:ℕ):ℤ)] := by
    have inv : (v:ZMod (3*k))*m = 1 := (unit_cast cd).unit.inv_val
    refine (ed.mul_left (u:ℤ)).trans ?_
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      eu,mul_left_comm,inv,mul_one]
    norm_num
  refine ⟨u, (Nat.coprime_mul_iff_right.mp cu).2,?_,be,?_⟩
  · have n := Nat.prime_three.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp cu).1.symm
    intro h
    have d := Int.natCast_dvd.mp (show (↑(3:ℕ):ℤ) ∣ (u:ℤ)*a from Int.dvd_iff_emod_eq_zero.mpr h)
    rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.prime_three.dvd_mul] at d
    exact ha (Int.dvd_iff_emod_eq_zero.mp (Int.natCast_dvd.mpr (d.resolve_left n)))
  · exact (scaling up cu a b).symm.trans (respect up (Int.ModEq.refl _) be)

theorem on_unit (l : Level k ps) (up : Level (3*k) (3::ps)) (no : ¬ 3 ∣ k)
    (full : Full k ps) (sign : Twist k d q) (dk : d ∣ k) (big : 1 < d)
    (a b : ℤ) (ha : a%3 ≠ 0) (hb : b%3 = 0) (co : b.natAbs.Coprime k)
    (unit : a.natAbs.Coprime k) : addThree k ps a b = 0 := by
  obtain ⟨u,cu,hu,_,e⟩ := scale up no a b ha hb co
  have g : (1:ℤ).natAbs.gcd k = ((u:ℤ)*a).natAbs.gcd k := by
    rw [Int.natAbs_mul,Int.natAbs_natCast,cu.gcd_mul_left_cancel,unit.gcd_eq_one];simp
  have nd : ¬ (d:ℤ) ∣ 1 := by rw [Int.natCast_dvd,Int.natAbs_one,Nat.dvd_one];omega
  have n := mt (dvd_trans (Int.natCast_dvd_natCast.mpr dk)) nd
  have t : ¬ (k:ℤ) ∣ (u:ℤ)*a := by
    rw [Int.natCast_dvd,← Nat.gcd_eq_right_iff_dvd,← g,Nat.gcd_eq_right_iff_dvd]
    exact mt Int.natCast_dvd.mpr n
  obtain ⟨_,_,_,r⟩ := twisted l up no full sign dk 1 _ (by decide) hu g n t
  rw [if_neg nd,add_value l no 1 (by decide),IntervalConstant.zero l no,add_zero] at r
  exact e.trans r

theorem residue (l : Level k ps) (up : Level (3*k) (3::ps)) (no : ¬ 3 ∣ k)
    (full : Full k ps) (sign : Twist k d q) (eq : k = d*q)
    (a b : ℤ) (ha : a%3 ≠ 0) (hb : b%3 = 0) (co : b.natAbs.Coprime k)
    (da : (d:ℤ) ∣ a) (nb : (b:ZMod q) ≠ 0) (t : ℤ)
    (ht : t%3 ≠ 0) (dt : (d:ℤ) ∣ t) (nt : (t:ZMod q) ≠ 0)
    (et : (t:ZMod q) = 3*a/b) : addThree k ps a b = addThree k ps t 3 := by
  obtain ⟨u,_,hu,be,e⟩ := scale up no a b ha hb co
  have r : (↑((u:ℤ)*b):ZMod q) = (↑(3:ℤ):ZMod q) := by
    rw [ZMod.intCast_eq_intCast_iff]
    exact be.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right
      (by rw [eq];exact dvd_mul_left _ _) 3))
  push_cast at r
  have h : (↑((u:ℤ)*a):ZMod q) = 1*t := by
    rw [et,one_mul,eq_div_iff nb,Int.cast_mul,Int.cast_natCast,mul_right_comm,r]
  have w := ratio l up no full sign eq t _ ht hu dt (dvd_mul_of_dvd_right da _) nt 1 one_ne_zero h
  have z : bit (1:ZMod q) = 0 := by simp [bit]
  rw [z] at w
  exact e.trans ((show ∀ a b : Bit, a+b=0 → a=b by decide) _ _ w)

end FirstPrimes.ExceptionalScale
