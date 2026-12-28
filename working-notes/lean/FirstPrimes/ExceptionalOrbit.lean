import FirstPrimes.UnitOrbit
import FirstPrimes.ThreeCharacter

namespace FirstPrimes.ExceptionalOrbit
open FirstPrimes.ResidueMoves FirstPrimes.FloorBoundary FirstPrimes.ClassReduction
open FirstPrimes.TransferBits FirstPrimes.VanishingBridge FirstPrimes.UnitOrbit
open FirstPrimes.Adjacent FirstPrimes.ThreeCharacter

variable {k d q : ℕ} {ps : List ℕ} [Fact q.Prime]

def Twist (k d q : ℕ) [Fact q.Prime] := ∀ s : ℤ, Odd s → s%3 ≠ 0 → ¬ (k:ℤ) ∣ s →
  ∀ u : ℕ, u.Coprime (6*k) →
    J k (s*u) + J k s = if (d:ℤ) ∣ s then bit (u : ZMod q) else 0

theorem twisted (l : Level k ps) (up : Level (3*k) (3::ps))
    (no : ¬ 3 ∣ k) (full : Full k ps) (sign : Twist k d q) (dk : d ∣ k)
    (s t : ℤ) (hs : s%3 ≠ 0) (ht : t%3 ≠ 0) (g : s.natAbs.gcd k = t.natAbs.gcd k)
    (ds : ¬ (k:ℤ) ∣ s) (dt : ¬ (k:ℤ) ∣ t) :
    ∃ u : ℕ, u.Coprime (6*k) ∧ s*u ≡ t [ZMOD (k:ℤ)] ∧
      addThree k ps t 3 + addThree k ps s 3 =
        if (d:ℤ) ∣ s then bit (u:ZMod q) else 0 := by
  obtain ⟨a,oa,ha,ea⟩ := representative up.odd (dvd_mul_right _ _) s hs
  obtain ⟨b,ob,hb,eb⟩ := representative up.odd (dvd_mul_right _ _) t ht
  have de := Int.natCast_dvd_natCast.mpr (dvd_mul_left k 3)
  rw [gcd_eq (ea.of_dvd de),gcd_eq (eb.of_dvd de)] at g
  obtain ⟨u,hu,e⟩ := transport l.pos oa ob ha hb g
  obtain ⟨o,h⟩ := good hu oa ha
  have eq := e.trans eb.symm
  have da := mt (div_iff (dvd_mul_left _ _) ea).mpr ds
  have db := mt (div_iff (dvd_mul_left _ _) eq).mp dt
  refine ⟨u,hu,((ea.mul_right (u:ℤ)).trans eq).of_dvd de,?_⟩
  have e' : addThree k ps t 3 = addThree k ps (a*u) 3 := respect up eq.symm (Int.ModEq.refl _)
  have e'' : addThree k ps s 3 = addThree k ps a 3 := respect up ea (Int.ModEq.refl _)
  rw [e',e'',adjoined_value l no full _ o h db,adjoined_value l no full _ oa ha da,
    sign _ oa ha da _ hu]
  simp only [div_iff (dvd_trans dk (dvd_mul_left _ _)) ea]

theorem class_gcd (eq : k = d*q) (s : ℤ) (ds : (d:ℤ) ∣ s) (nz : (s:ZMod q) ≠ 0) :
    s.natAbs.gcd k = d ∧ ¬ (k:ℤ) ∣ s := by
  have n : q.Prime := Fact.out
  rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd] at nz
  have co := n.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr nz)
  rw [eq]
  refine ⟨?_,fun h => nz (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _)) h)⟩
  rw [Nat.gcd_comm,co.gcd_mul_right_cancel,Nat.gcd_eq_left_iff_dvd]
  exact Int.natCast_dvd.mp ds

theorem ratio (l : Level k ps) (up : Level (3*k) (3::ps))
    (no : ¬ 3 ∣ k) (full : Full k ps) (sign : Twist k d q) (eq : k = d*q)
    (s t : ℤ) (hs : s%3 ≠ 0) (ht : t%3 ≠ 0) (ds : (d:ℤ) ∣ s) (dt : (d:ℤ) ∣ t)
    (ns : (s:ZMod q) ≠ 0) (a : ZMod q) (na : a ≠ 0) (e : (t:ZMod q) = a*s) :
    addThree k ps t 3 + addThree k ps s 3 = bit a := by
  obtain ⟨gs,ks⟩ := class_gcd eq s ds ns
  obtain ⟨gt,kt⟩ := class_gcd eq t dt (e.symm ▸ mul_ne_zero na ns : (t:ZMod q) ≠ 0)
  obtain ⟨u,_,eu,h⟩ := twisted l up no full sign (eq ▸ dvd_mul_right _ _) _ _ hs ht
    (gs.trans gt.symm) ks kt
  have f : (↑(s*u:ℤ):ZMod q) = t := by
    rw [ZMod.intCast_eq_intCast_iff]
    exact eu.of_dvd (Int.natCast_dvd_natCast.mpr (show q ∣ k by rw [eq];exact dvd_mul_left _ _))
  rw [Int.cast_mul,Int.cast_natCast,e,mul_comm] at f
  rw [h,if_pos ds,mul_right_cancel₀ ns f]

theorem witness (no : ¬ 3 ∣ k) (eq : k = d*q) (co : d.Coprime q) (x : ZMod q) :
    ∃ y : ℤ, y%3=2 ∧ (d:ℤ) ∣ y ∧ (y:ZMod q)=x := by
  obtain ⟨u,ud,uq⟩ := Nat.chineseRemainder co 0 x.val
  obtain ⟨y,hy,hu⟩ := Nat.chineseRemainder (Nat.prime_three.coprime_iff_not_dvd.mpr no) 2 u
  rw [eq] at hu
  refine ⟨y,by simpa [Int.ModEq] using Int.natCast_modEq_iff.mpr hy,?_,?_⟩
  · exact Int.natCast_dvd_natCast.mpr ((((hu.of_dvd (dvd_mul_right _ _)).trans ud).dvd_iff
      (dvd_refl d)).mpr (dvd_zero _))
  · have e : (y:ZMod q) = x.val := by
      rw [ZMod.natCast_eq_natCast_iff];exact (hu.of_dvd (dvd_mul_left _ _)).trans uq
    rw [Int.cast_natCast,e,ZMod.natCast_zmod_val]

end FirstPrimes.ExceptionalOrbit
