import FirstPrimes.AdjoinedClasses
import Mathlib.Data.ZMod.Units

namespace FirstPrimes.UnitOrbit
open FirstPrimes.ResidueMoves FirstPrimes.FloorBoundary FirstPrimes.ClassReduction
open FirstPrimes.TransferBits FirstPrimes.VanishingBridge

variable {k : ℕ} {ps : List ℕ}

theorem as_unit (pos : 0 < k) (x : ℤ) :
    ∃ u : (ZMod k)ˣ, (x:ZMod k) = u * (x.natAbs.gcd k : ℕ) := by
  letI : NeZero k := ⟨pos.ne'⟩
  obtain ⟨d,dd,u,hu,e⟩ := ZMod.eq_unit_mul_divisor (x:ZMod k)
  have h : x ≡ (↑u.val:ℤ)*d [ZMOD (k:ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,e]
  have a : u.val.Coprime k := (ZMod.isUnit_iff_coprime _ _).mp (by rw [ZMod.natCast_zmod_val];exact hu)
  refine ⟨hu.unit,?_⟩
  rw [gcd_eq h,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,a.gcd_mul_left_cancel,
    Nat.gcd_eq_left_iff_dvd.mpr dd,IsUnit.unit_spec,e]

theorem six {s : ℤ} (o : Odd s) (h : s%3 ≠ 0) : Nat.Coprime 6 s.natAbs := by
  rw [show 6 = 2*3 by decide,Nat.coprime_mul_iff_left,Nat.prime_two.coprime_iff_not_dvd,
    Nat.prime_three.coprime_iff_not_dvd,← Int.natCast_dvd,← Int.natCast_dvd]
  obtain ⟨r,hr⟩ := o
  norm_num
  omega

theorem transport (pos : 0 < k) {s t : ℤ} (os : Odd s) (ot : Odd t) (hs : s%3 ≠ 0)
    (ht : t%3 ≠ 0) (g : s.natAbs.gcd k = t.natAbs.gcd k) :
    ∃ u : ℕ, u.Coprime (6*k) ∧ s*u ≡ t [ZMOD (↑(3*k:ℕ):ℤ)] := by
  have h : s.natAbs.gcd (6*k) = t.natAbs.gcd (6*k) := by
    rw [Nat.gcd_comm,(six os hs).gcd_mul_left_cancel,Nat.gcd_comm,
      Nat.gcd_comm t.natAbs,(six ot ht).gcd_mul_left_cancel,Nat.gcd_comm k,g]
  letI : NeZero (6*k) := ⟨by omega⟩
  obtain ⟨a,ha⟩ := as_unit (show 0 < 6*k by omega) s
  obtain ⟨b,hb⟩ := as_unit (show 0 < 6*k by omega) t
  let u := b*a⁻¹
  refine ⟨(u:ZMod (6*k)).val,(ZMod.isUnit_iff_coprime _ _).mp
    (by rw [ZMod.natCast_zmod_val];exact u.isUnit),?_⟩
  apply Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (show 3*k ∣ 6*k from ⟨2,by ring⟩))
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val,ha,h,hb,
    mul_comm _ (u:ZMod (6*k)),← mul_assoc,← Units.val_mul,show u*a=b by simp [u]]

def Invariant (k : ℕ) := ∀ s : ℤ, Odd s → s%3 ≠ 0 → ¬ (k:ℤ) ∣ s →
  ∀ u : ℕ, u.Coprime (6*k) → J k (s*u) = J k s

theorem good {u : ℕ} (hu : u.Coprime (6*k)) {s : ℤ} (os : Odd s) (hs : s%3 ≠ 0) :
    Odd (s*u) ∧ (s*u)%3 ≠ 0 := by
  have co : Nat.Coprime 6 u := (Nat.coprime_mul_iff_left.mp hu.symm).1
  rw [show 6 = 2*3 by decide,Nat.coprime_mul_iff_left,Nat.prime_two.coprime_iff_not_dvd,
    Nat.prime_three.coprime_iff_not_dvd] at co
  refine ⟨os.mul (by exact_mod_cast (show Odd u from ⟨u/2,by omega⟩)),?_⟩
  intro e
  have d := Int.natCast_dvd.mp (show (↑(3:ℕ):ℤ) ∣ s*u from Int.dvd_iff_emod_eq_zero.mpr e)
  rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.prime_three.dvd_mul] at d
  exact hs (Int.dvd_iff_emod_eq_zero.mp (Int.natCast_dvd.mpr (d.resolve_right co.2)))

theorem constant (pos : 0 < k) (inv : Invariant k)
    (per : ∀ a b : ℤ, Odd a → Odd b → a%3 ≠ 0 → b%3 ≠ 0 → ¬ (k:ℤ) ∣ a →
      ¬ (k:ℤ) ∣ b → a ≡ b [ZMOD (↑(3*k:ℕ):ℤ)] → J k a = J k b) : Constant k := by
  intro s t os ot hs ht ds dt g
  obtain ⟨u,hu,e⟩ := transport pos os ot hs ht g
  obtain ⟨o,h⟩ := good hu os hs
  rw [← inv s os hs ds u hu]
  exact per _ _ o ot h ht (mt (div_iff (dvd_mul_left _ _) e).mp dt) dt e

theorem paired (l : Level k ps) (up : Level (3*k) ps) (div : 3 ∣ k)
    (cover : Covers (3*k) ps) (full : Full (3*k) ps) (sign : Invariant (3*k))
    (x y : ℤ) (hx : x%3 ≠ 0) (hy : y%3 ≠ 0) : compareThree k ps x y = 0 := by
  apply ClassReduction.paired l up div cover full _ x y hx hy
  apply constant up.pos sign
  intro a b oa ob ha hb _ _ eq
  rw [← paired_value l up div full a oa ha,← paired_value l up div full b ob hb]
  exact (both l up cover).eq (eq.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_left _ _))) (Int.ModEq.refl _)

theorem adjoined (l : Level k ps) (up : Level (3*k) (3::ps))
    (no : ¬ 3 ∣ k) (cover : Covers (3*k) (3::ps)) (full : Full k ps) (sign : Invariant k)
    (x z : ℤ) : addThree k ps x z = 0 := by
  apply AdjoinedClasses.adjoined l up no cover full _ x z
  apply constant l.pos sign
  intro a b oa ob ha hb da db eq
  rw [← adjoined_value l no full a oa ha da,← adjoined_value l no full b ob hb db]
  exact respect up eq (Int.ModEq.refl _)

end FirstPrimes.UnitOrbit
